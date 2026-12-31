//! `mpmath.matrix`: what a lambdified matrix gives. The object holds its
//! rows as a list of lists of mpmath numbers.

use rsympy_mpf::ctx as mp;
use rsympy_mpf::ctx::Value;
use rsympy_mpf::{Mpf, mpf_abs, mpf_sum};

use super::super::core::mpnum::{from_value, value};
use super::super::dispatch;
use super::super::eval::{index, py_eq, slice_places, type_name};
use super::super::instance::Instance;
use super::super::objects::MPMATRIX;
use super::super::pyobj::Obj;
use super::mp::converted;
use crate::error::{ErrorKind, not_ported, raise};

fn listed(o: &Obj) -> bool {
    matches!(o, Obj::List(_) | Obj::Tuple(_))
}

fn new(rows: Vec<Vec<Obj>>) -> Obj {
    let rows = rows.into_iter().map(Obj::list).collect();
    Obj::Inst(Instance::new(MPMATRIX, Obj::list(rows), vec![]))
}

/// The rows, if it is one.
fn rows(o: &Obj) -> Option<Vec<Vec<Obj>>> {
    match o {
        Obj::Inst(i) if i.path() == MPMATRIX => {
            let rows = dispatch::iterate(&i.base());
            Some(rows.iter().map(dispatch::iterate).collect())
        }
        _ => None,
    }
}

/// `mpmath.matrix(rows)`, or of a list, which is a column.
pub(super) fn matrix(o: &Obj) -> Obj {
    if rows(o).is_some() {
        return o.clone(); // (nothing here changes one)
    }
    if !listed(o) {
        not_ported(format!("mpmath.matrix of a {}", type_name(o)));
    }
    let convert = |x: &Obj| from_value(&converted(x));
    let items = dispatch::iterate(o);
    let Some(first) = items.first() else {
        raise(ErrorKind::IndexError, "list index out of range")
    };
    if !listed(first) {
        return new(items.iter().map(|x| vec![convert(x)]).collect());
    }
    let row = |r: &Obj| dispatch::iterate(r).iter().map(convert).collect();
    let all: Vec<Vec<Obj>> = items.iter().map(row).collect();
    if all.iter().any(|r| r.len() != all[0].len()) {
        not_ported("mpmath.matrix of rows of different lengths");
    }
    new(all)
}

/// `mpmath.mnorm(A, p=1)`.
pub(super) fn mnorm(a: &Obj, p: Option<&Obj>) -> Obj {
    let all = rows(&matrix(a)).expect("a matrix");
    let absolute = |x: &Obj| match value(x) {
        Some(Value::Mpf(m)) => mpf_abs(&m, 0, mp::rounding()),
        _ => not_ported("mpmath.mnorm of complex numbers"),
    };
    let p = p.map_or(Some(1.0), |p| match p {
        Obj::Int(i) => i.to_f64(),
        Obj::Float(x) => Some(*x),
        _ => None,
    });
    let cols = all.first().map_or(0, Vec::len);
    let lines: Vec<Vec<Mpf>> = match p {
        Some(1.0) => (0..cols)
            .map(|j| all.iter().map(|r| absolute(&r[j])).collect())
            .collect(),
        Some(f64::INFINITY) => all
            .iter()
            .map(|r| r.iter().map(absolute).collect())
            .collect(),
        _ => not_ported("mpmath.mnorm with this p"),
    };
    let sums = lines
        .iter()
        .map(|v| Value::Mpf(mpf_sum(v, mp::prec(), mp::rounding(), false)));
    let largest = sums.reduce(|a, b| {
        let above = matches!((&a, &b), (Value::Mpf(x), Value::Mpf(y)) if rsympy_mpf::mpf_gt(y, x));
        if above { b } else { a }
    });
    from_value(&largest.unwrap_or_else(|| not_ported("mpmath.mnorm of an empty matrix")))
}

/// `str(m)` or `repr(m)`.
pub(in crate::parsing) fn py_str(o: &Obj, repr: bool) -> Option<String> {
    let all = rows(o)?;
    let text = |x: &Obj, repr| super::super::core::mpnum::py_str(x, repr).unwrap_or_default();
    if repr {
        let one = |x: &Obj| match value(x) {
            Some(Value::Mpf(_)) => format!("'{}'", text(x, false)),
            _ => text(x, true),
        };
        let row = |r: &Vec<Obj>| format!("[{}]", r.iter().map(one).collect::<Vec<_>>().join(", "));
        let rows: Vec<String> = all.iter().map(row).collect();
        return Some(format!("matrix(\n[{}])", rows.join(",\n ")));
    }
    let cells: Vec<Vec<String>> = all
        .iter()
        .map(|r| r.iter().map(|x| text(x, false)).collect())
        .collect();
    let width = |j: usize| cells.iter().map(|r| r[j].len()).max().unwrap_or(0);
    let row = |r: &Vec<String>| {
        let padded = r.iter().enumerate();
        let padded = padded.map(|(j, t)| rsympy_num::rjust(t, width(j), ' '));
        format!("[{}]", padded.collect::<Vec<_>>().join("  "))
    };
    Some(cells.iter().map(row).collect::<Vec<_>>().join("\n"))
}

pub(super) fn attribute(o: &Obj, name: &str) -> Option<Obj> {
    let all = rows(o)?;
    let cols = all.first().map_or(0, Vec::len);
    match name {
        "rows" => Some(Obj::Int(all.len().into())),
        "cols" => Some(Obj::Int(cols.into())),
        "T" => Some(new((0..cols)
            .map(|j| all.iter().map(|r| r[j].clone()).collect())
            .collect())),
        _ => None,
    }
}

pub(super) fn iterate(o: &Obj) -> Option<Vec<Obj>> {
    Some(rows(o)?.concat())
}

pub(super) fn len(o: &Obj) -> Option<usize> {
    let all = rows(o)?;
    Some(match all.as_slice() {
        [row] => row.len(),
        v => v.len(),
    })
}

/// `m[i, j]`, or `m[i]` of one row or column.
pub(super) fn subscript(o: &Obj, key: &Obj) -> Option<Obj> {
    let all = rows(o)?;
    let at = |i: &Obj| {
        let i = index(i).and_then(|i| i.as_i64());
        i.and_then(|i| usize::try_from(i).ok())
            .unwrap_or_else(|| not_ported("an index of an mpmath.matrix like this"))
    };
    let whole = Obj::Int(0.into());
    let (i, j) = match key {
        Obj::Tuple(v) if v.len() == 2 => (&v[0], &v[1]),
        // (`isinstance(key, int)`, or else it is a pair)
        Obj::Expr(_) => raise(
            ErrorKind::TypeError,
            format!("'{}' object is not subscriptable", type_name(key)),
        ),
        k if all.len() == 1 => (&whole, k),
        k if all.iter().all(|r| r.len() == 1) => (k, &whole),
        _ => raise(ErrorKind::IndexError, "insufficient indices for matrix"),
    };
    if matches!(i, Obj::Slice(_)) || matches!(j, Obj::Slice(_)) {
        let places = |k: &Obj, n: usize, what: &str| -> Vec<usize> {
            let Obj::Slice(s) = k else {
                return vec![at(k)];
            };
            let bound = |o: &Obj| {
                if matches!(o, Obj::None) {
                    return None;
                }
                Some(
                    index(o)
                        .and_then(|i| i.as_i64())
                        .unwrap_or_else(|| not_ported("a slice of an mpmath.matrix like this")),
                )
            };
            if bound(&s.0).is_some_and(|i| i < 0) || bound(&s.1).is_some_and(|i| i > n as i64 + 1) {
                let text = format!("{what} index out of bounds");
                raise(ErrorKind::IndexError, text);
            }
            slice_places(s, n).collect()
        };
        let (rows, cols) = (
            places(i, all.len(), "Row"),
            places(j, all.first().map_or(0, Vec::len), "Column"),
        );
        let entry = |i: usize, j: usize| {
            let found = all.get(i).and_then(|r| r.get(j)).cloned();
            found.unwrap_or_else(|| not_ported("a place outside an mpmath.matrix, with a slice"))
        };
        return Some(new(rows
            .iter()
            .map(|&i| cols.iter().map(|&j| entry(i, j)).collect())
            .collect()));
    }
    let (i, j) = (at(i), at(j));
    let found = all.get(i).and_then(|r| r.get(j)).cloned();
    Some(found.unwrap_or_else(|| raise(ErrorKind::IndexError, "matrix index out of range")))
}

pub(super) fn eq(a: &Obj, b: &Obj) -> Option<bool> {
    let (x, y) = (rows(a)?, rows(b)?);
    let same = |x: &Vec<Obj>, y: &Vec<Obj>| {
        x.len() == y.len() && x.iter().zip(y).all(|(x, y)| py_eq(x, y))
    };
    Some(x.len() == y.len() && x.iter().zip(&y).all(|(x, y)| same(x, y)))
}
