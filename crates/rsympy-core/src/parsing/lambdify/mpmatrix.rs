//! `mpmath.matrix`: what a lambdified matrix gives. The object holds its
//! rows as a list of lists of mpmath numbers.

use rsympy_mpf::ctx as mp;
use rsympy_mpf::ctx::Value;
use rsympy_mpf::{Mpf, ROUND_FAST, mpf_abs, mpf_mul, mpf_neg, mpf_sum};

use super::super::ast::Kind;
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

/// An entry as the matrix keeps it: any zero is `ctx.zero`.
fn entry(v: &Value) -> Obj {
    match v {
        Value::Mpc((re, im)) if *re == rsympy_mpf::FZERO && *im == rsympy_mpf::FZERO => {
            from_value(&Value::Mpf(rsympy_mpf::FZERO))
        }
        v => from_value(v),
    }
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
    let convert = |x: &Obj| entry(&converted(x));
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

type Rows = Vec<Vec<Obj>>;

/// `f` of each entry, in a new matrix.
fn each(a: &Rows, f: impl Fn(usize, usize, &Obj) -> Obj) -> Obj {
    let mut out = Vec::with_capacity(a.len());
    for (i, r) in a.iter().enumerate() {
        let made = |(j, x)| entry(&converted(&f(i, j, x)));
        out.push(r.iter().enumerate().map(made).collect());
    }
    new(out)
}

fn cols(a: &Rows) -> usize {
    a.first().map_or(0, Vec::len)
}

/// `ctx.fdot(pairs)`: the sum is rounded once.
fn fdot(pairs: impl Iterator<Item = (Value, Value)>) -> Value {
    let (mut re, mut im) = (vec![], vec![]);
    let times = |a: &Mpf, b: &Mpf| mpf_mul(a, b, 0, ROUND_FAST);
    for (a, b) in pairs {
        match (&a, &b) {
            (Value::Mpf(a), Value::Mpf(b)) => re.push(times(a, b)),
            (Value::Mpf(x), Value::Mpc(z)) | (Value::Mpc(z), Value::Mpf(x)) => {
                re.push(times(x, &z.0));
                im.push(times(x, &z.1));
            }
            (Value::Mpc(a), Value::Mpc(b)) => {
                re.push(times(&a.0, &b.0));
                re.push(mpf_neg(&times(&a.1, &b.1), 0, ROUND_FAST));
                im.push(times(&a.0, &b.1));
                im.push(times(&a.1, &b.0));
            }
        }
    }
    let sum = |v: &[Mpf]| mpf_sum(v, mp::prec(), mp::rounding(), false);
    match im.is_empty() {
        true => Value::Mpf(sum(&re)),
        false => Value::Mpc((sum(&re), sum(&im))),
    }
}

fn product(a: &Rows, b: &Rows) -> Rows {
    if cols(a) != b.len() {
        let text = "dimensions not compatible for multiplication";
        raise(ErrorKind::ValueError, text);
    }
    rsympy_num::limit::steps(a.len().saturating_mul(b.len()).saturating_mul(cols(b)));
    let get = |x: &Obj| value(x).expect("a number");
    let at = |r: &Vec<Obj>, j: usize| {
        let pairs = r.iter().zip(b).map(|(x, s)| (get(x), get(&s[j])));
        entry(&fdot(pairs))
    };
    a.iter()
        .map(|r| (0..cols(b)).map(|j| at(r, j)).collect())
        .collect()
}

/// `matrix.__pow__`.
fn power(a: &Rows, n: &Obj) -> Obj {
    let error = |text: &str| -> ! { raise(ErrorKind::ValueError, text.to_string()) };
    let n = match n {
        Obj::Int(n) => n.as_i64().unwrap_or_else(|| not_ported("a huge exponent")),
        Obj::Bool(b) => i64::from(*b),
        _ => error("only integer exponents are supported"),
    };
    if a.len() != cols(a) {
        error("only powers of square matrices are defined");
    }
    if n < 0 {
        not_ported("the inverse of an mpmath.matrix");
    }
    if n == 0 {
        let one = |i, j| Obj::Int(i64::from(i == j).into());
        return each(a, |i, j, _| one(i, j));
    }
    let (mut y, mut z, mut i): (Option<Rows>, Rows, i64) = (None, a.clone(), n);
    loop {
        if i % 2 == 1 {
            y = Some(match &y {
                // y = 1
                None => rows(&scaled(&z, &Obj::Int(1.into()))).expect("a matrix"),
                Some(y) => product(y, &z),
            });
        }
        i /= 2;
        if i == 0 {
            return new(y.expect("n is not 0"));
        }
        z = product(&z, &z);
    }
}

fn scaled(a: &Rows, by: &Obj) -> Obj {
    each(a, |_, _, x| dispatch::binary("*", by, x))
}

fn sum(a: &Rows, b: &Obj, what: &str) -> Obj {
    let Some(other) = rows(b) else {
        return each(a, |_, _, x| dispatch::binary("+", x, b));
    };
    if (a.len(), cols(a)) != (other.len(), cols(&other)) {
        let text = format!("incompatible dimensions for {what}");
        raise(ErrorKind::ValueError, text);
    }
    each(a, |i, j, x| dispatch::binary("+", x, &other[i][j]))
}

/// The operators of `matrix`, with another or with a number.
pub(in crate::parsing) fn binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    let (x, y) = (rows(a), rows(b));
    if x.is_none() && y.is_none() {
        return None;
    }
    if let (Obj::Expr(e), Some(_)) = (a, &y)
        && e.is_a(crate::Tag::Expr)
        && op != Kind::Add
    {
        // Expr's operators sympify the matrix (but `__add__` leaves it to
        // the matrix's `__radd__`)
        let b = super::super::eval::sympify(b);
        return Some(dispatch::binary(super::super::eval::op_symbol(op), a, &b));
    }
    let number = |o: &Obj| {
        matches!(
            o,
            Obj::Int(_) | Obj::Float(_) | Obj::Complex(..) | Obj::Bool(_)
        ) || matches!(o, Obj::Expr(e) if e.is_a(crate::Tag::Expr))
            || value(o).is_some()
    };
    if x.is_none() && !number(a) || y.is_none() && !number(b) {
        return None;
    }
    let minus = Obj::Int((-1).into());
    let negative = |o: &Obj| match rows(o) {
        Some(o) => scaled(&o, &minus),
        None => dispatch::binary("*", o, &minus),
    };
    Some(match (op, x, y) {
        (Kind::Mult | Kind::MatMult, Some(x), Some(y)) => new(product(&x, &y)),
        (Kind::Mult, Some(x), None) => scaled(&x, b),
        (Kind::Mult, None, Some(y)) => scaled(&y, a),
        (Kind::Add, Some(x), _) => sum(&x, b, "addition"),
        (Kind::Add, None, Some(y)) => sum(&y, a, "addition"),
        (Kind::Sub, Some(x), _) => sum(&x, &negative(b), "subtraction"),
        // -self + other
        (Kind::Sub, None, Some(_)) => sum(&rows(&negative(b))?, a, "addition"),
        (Kind::Div, Some(x), None) => each(&x, |_, _, x| dispatch::binary("/", x, b)),
        (Kind::Div, Some(_), Some(_)) => raise(ErrorKind::AssertionError, ""),
        (Kind::Pow, Some(x), _) => power(&x, b),
        _ => return None,
    })
}

pub(in crate::parsing) fn unary(op: Kind, a: &Obj) -> Option<Obj> {
    let by = match op {
        Kind::USub => -1,
        Kind::UAdd => 1,
        _ => return None,
    };
    Some(scaled(&rows(a)?, &Obj::Int(by.into())))
}
