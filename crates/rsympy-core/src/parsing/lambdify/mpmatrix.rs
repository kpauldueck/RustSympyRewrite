//! `mpmath.matrix`: what a lambdified matrix gives. The object holds its
//! rows as a list of lists of mpmath numbers.

use rsympy_mpf::ctx as mp;
use rsympy_mpf::ctx::Value;
use rsympy_mpf::{Mpf, ROUND_FAST, mpf_mul, mpf_neg, mpf_sum};

use super::super::ast::Kind;
use super::super::core::mpnum::{from_value, value};
use super::super::dispatch;
use super::super::eval::Args;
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

/// `mpmath.matrix(m, n)`: zeros.
pub(super) fn zeros(m: &Obj, n: &Obj) -> Obj {
    let size = |o: &Obj| match o {
        Obj::Int(n) => n.as_i64().and_then(|n| usize::try_from(n).ok()),
        _ => raise(ErrorKind::TypeError, "expected int"),
    };
    let (Some(m), Some(n)) = (size(m), size(n)) else {
        not_ported("an mpmath.matrix of this size")
    };
    if m == 0 && n != 0 {
        not_ported("an mpmath.matrix without rows");
    }
    rsympy_num::limit::steps(m.saturating_mul(n));
    let zero = from_value(&Value::Mpf(rsympy_mpf::FZERO));
    new((0..m).map(|_| vec![zero.clone(); n]).collect())
}

/// `mpmath.matrix(rows)`, or of a list, which is a column.
pub(super) fn matrix(o: &Obj) -> Obj {
    if let Some(all) = rows(o) {
        return new(all);
    }
    if matches!(o, Obj::Int(_)) {
        return zeros(o, o);
    }
    if super::super::matobj::is_matrix(o)
        || matches!(o, Obj::Inst(i) if i.path().starts_with("numpy."))
    {
        return matrix(&dispatch::method(o, "tolist", vec![], vec![]));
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

/// `str(m)` or `repr(m)`.
pub(in crate::parsing) fn py_str(o: &Obj, repr: bool) -> Option<String> {
    let all = rows(o)?;
    let text = |x: &Obj, repr| super::super::core::mpnum::py_str(x, repr).unwrap_or_default();
    if repr {
        // (`s[:-3]` of the text without rows)
        if all.is_empty() || all[0].is_empty() {
            not_ported("repr of an empty mpmath.matrix");
        }
        let one = |x: &Obj| match value(x) {
            Some(Value::Mpf(_)) => format!("'{}'", text(x, false)),
            _ => text(x, true),
        };
        let row = |r: &Vec<Obj>| format!("[{}]", r.iter().map(one).collect::<Vec<_>>().join(", "));
        let rows: Vec<String> = all.iter().map(row).collect();
        return Some(format!("matrix(\n[{}])", rows.join(",\n ")));
    }
    Some(table(&all, |x| text(x, false)))
}

/// `matrix.__nstr__` with the text of an entry.
pub(super) fn nstr(o: &Obj, text: impl Fn(&Obj) -> String) -> Option<String> {
    Some(table(&rows(o)?, text))
}

fn table(all: &Rows, text: impl Fn(&Obj) -> String) -> String {
    let line = |r: &Vec<Obj>| r.iter().map(&text).collect();
    let cells: Vec<Vec<String>> = all.iter().map(line).collect();
    let width = |j: usize| cells.iter().map(|r| r[j].len()).max().unwrap_or(0);
    let row = |r: &Vec<String>| {
        let padded = r.iter().enumerate();
        let padded = padded.map(|(j, t)| rsympy_num::rjust(t, width(j), ' '));
        format!("[{}]", padded.collect::<Vec<_>>().join("  "))
    };
    cells.iter().map(row).collect::<Vec<_>>().join("\n")
}

fn transposed(all: &Rows) -> Obj {
    let column = |j: usize| all.iter().map(|r| r[j].clone()).collect();
    new((0..cols(all)).map(column).collect())
}

fn conjugate(all: &Rows) -> Rows {
    let one = |x: &Obj| entry(&mp::conj(&converted(x)));
    all.iter().map(|r| r.iter().map(one).collect()).collect()
}

pub(super) fn attribute(o: &Obj, name: &str) -> Option<Obj> {
    let (m, n) = size(o)?;
    match name {
        "rows" => Some(Obj::Int(m.into())),
        "cols" => Some(Obj::Int(n.into())),
        "T" => Some(transposed(&rows(o)?)),
        "H" => Some(transposed(&conjugate(&rows(o)?))),
        // (what `LU_decomp` keeps)
        "_LU" => match o {
            Obj::Inst(i) => Some(i.find("_LU").unwrap_or(Obj::None)),
            _ => None,
        },
        _ => None,
    }
}

/// `m.rows = n` and `m.cols = n`: whether it is one.
pub(in crate::parsing) fn set_attribute(o: &Obj, name: &str, v: &Obj) -> bool {
    let (Some(mut all), "rows" | "cols") = (rows(o), name) else {
        return false;
    };
    let Some(n) = index(v)
        .and_then(|n| n.as_i64())
        .and_then(|n| usize::try_from(n).ok())
    else {
        not_ported("an mpmath.matrix of this size")
    };
    let zero = from_value(&Value::Mpf(rsympy_mpf::FZERO));
    match name {
        "rows" => {
            let width = cols(&all);
            all.resize(n, vec![zero; width]);
        }
        _ => all.iter_mut().for_each(|r| r.resize(n, zero.clone())),
    }
    if let Obj::Inst(i) = o {
        i.set_base(Obj::list(all.into_iter().map(Obj::list).collect()));
    }
    true
}

/// Its methods.
pub(super) fn method(o: &Obj, name: &str, args: Args) -> Result<Obj, Args> {
    let Some(all) = rows(o) else {
        return Err(args);
    };
    if !args.kw.is_empty() {
        return Err(args);
    }
    Ok(match (name, args.pos.as_slice()) {
        ("copy" | "__copy__", []) => new(all),
        ("tolist", []) => Obj::list(all.into_iter().map(Obj::list).collect()),
        ("transpose", []) => transposed(&all),
        ("conjugate", []) => new(conjugate(&all)),
        ("transpose_conj", []) => transposed(&conjugate(&all)),
        ("apply", [f]) => each(&all, |_, _, x| dispatch::call(f, vec![x.clone()], vec![])),
        ("column", [n]) => {
            let n = index(n)
                .and_then(|n| n.as_i64())
                .and_then(|n| usize::try_from(n).ok());
            match n {
                Some(n) if n < cols(&all) => {
                    new(all.into_iter().map(|r| vec![r[n].clone()]).collect())
                }
                _ => raise(ErrorKind::IndexError, "matrix index out of range"),
            }
        }
        _ => return Err(args),
    })
}

/// The numbers of rows and columns.
fn size(o: &Obj) -> Option<(usize, usize)> {
    let Obj::Inst(i) = o else {
        return None;
    };
    if i.path() != MPMATRIX {
        return None;
    }
    let len = |o: &Obj| match o {
        Obj::List(v) => v.borrow().len(),
        o => dispatch::iterate(o).len(),
    };
    Some(match i.base() {
        Obj::List(v) => (v.borrow().len(), v.borrow().first().map_or(0, len)),
        base => (len(&base), dispatch::iterate(&base).first().map_or(0, len)),
    })
}

/// The two parts of an index, or the error for it.
fn places(o: &Obj, (m, n): (usize, usize), key: &Obj) -> Option<(Obj, Obj)> {
    let whole = Obj::Int(0.into());
    Some(match key {
        Obj::Tuple(v) if v.len() == 2 => (v[0].clone(), v[1].clone()),
        // (`isinstance(key, int)`, or else it is a pair)
        Obj::Expr(_) => raise(
            ErrorKind::TypeError,
            format!("'{}' object is not subscriptable", type_name(key)),
        ),
        k if m == 1 => (whole, k.clone()),
        k if n == 1 => (k.clone(), whole),
        _ if matches!(o, Obj::Inst(_)) => {
            raise(ErrorKind::IndexError, "insufficient indices for matrix")
        }
        _ => return None,
    })
}

fn place(i: &Obj) -> i64 {
    index(i)
        .and_then(|i| i.as_i64())
        .unwrap_or_else(|| not_ported("an index of an mpmath.matrix like this"))
}

/// The rows or columns that a part of an index with a slice means.
fn sliced(k: &Obj, n: usize, what: &str) -> Vec<i64> {
    let Obj::Slice(s) = k else {
        return vec![place(k)];
    };
    let bound = |o: &Obj| (!matches!(o, Obj::None)).then(|| place(o));
    if bound(&s.0).is_some_and(|i| i < 0) || bound(&s.1).is_some_and(|i| i > n as i64 + 1) {
        raise(ErrorKind::IndexError, format!("{what} index out of bounds"));
    }
    slice_places(s, n).map(|i| i as i64).collect()
}

/// `m[key] = v`: whether `o` is one.
pub(super) fn set_subscript(o: &Obj, key: &Obj, v: &Obj) -> bool {
    let (Some((m, n)), Obj::Inst(inst)) = (size(o), o) else {
        return false;
    };
    let Obj::List(base) = inst.base() else {
        not_ported("an mpmath.matrix kept like this")
    };
    let put = |i: i64, j: i64, x: Obj| {
        let at = |i: i64, n: usize| usize::try_from(i).ok().filter(|i| *i < n);
        let (Some(i), Some(j)) = (at(i, m), at(j, n)) else {
            not_ported("setting a place outside an mpmath.matrix")
        };
        match &base.borrow()[i] {
            Obj::List(r) => r.borrow_mut()[j] = x,
            _ => not_ported("an mpmath.matrix kept like this"),
        }
    };
    let (i, j) = places(o, (m, n), key).expect("one of them");
    if matches!(i, Obj::Slice(_)) || matches!(j, Obj::Slice(_)) {
        let (at_rows, at_cols) = (sliced(&i, m, "Row"), sliced(&j, n, "Column"));
        let new = rows(v);
        if let Some(new) = &new
            && (at_rows.len(), at_cols.len()) != (new.len(), cols(new))
        {
            raise(ErrorKind::ValueError, "Dimensions do not match");
        }
        let one = new.is_none().then(|| entry(&converted(v)));
        for (a, &i) in at_rows.iter().enumerate() {
            for (b, &j) in at_cols.iter().enumerate() {
                let x = match &new {
                    Some(new) => new[a][b].clone(),
                    None => one.clone().expect("a number"),
                };
                put(i, j, x);
            }
        }
        // (`return` comes after the cache is emptied)
    } else {
        let (i, j) = (place(&i), place(&j));
        if i >= m as i64 || j >= n as i64 {
            raise(ErrorKind::IndexError, "matrix index out of range");
        }
        put(i, j, entry(&converted(v)));
    }
    if inst.find("_LU").is_some() {
        inst.set("_LU", Obj::None);
    }
    true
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
    let (m, n) = size(o)?;
    let (i, j) = places(o, (m, n), key)?;
    let Obj::Inst(inst) = o else {
        return None;
    };
    let zero = || from_value(&Value::Mpf(rsympy_mpf::FZERO));
    if matches!(i, Obj::Slice(_)) || matches!(j, Obj::Slice(_)) {
        let all = rows(o)?;
        // (places that hold nothing are zero)
        let get = |i: i64, j: i64| {
            let (i, j) = (usize::try_from(i).ok()?, usize::try_from(j).ok()?);
            all.get(i)?.get(j).cloned()
        };
        let (at_rows, at_cols) = (sliced(&i, m, "Row"), sliced(&j, n, "Column"));
        let line = |i: &i64| {
            at_cols
                .iter()
                .map(|&j| get(*i, j).unwrap_or_else(zero))
                .collect()
        };
        return Some(new(at_rows.iter().map(line).collect()));
    }
    let (i, j) = (place(&i), place(&j));
    if i >= m as i64 || j >= n as i64 {
        raise(ErrorKind::IndexError, "matrix index out of range");
    }
    let (Ok(i), Ok(j)) = (usize::try_from(i), usize::try_from(j)) else {
        return Some(zero());
    };
    let of = |o: &Obj, i: usize| match o {
        Obj::List(v) => v.borrow()[i].clone(),
        o => dispatch::iterate(o)[i].clone(),
    };
    Some(of(&of(&inst.base(), i), j))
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
pub(super) fn fdot(pairs: impl Iterator<Item = (Value, Value)>) -> Value {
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
        let positive = power(a, &Obj::Int((-n).into()));
        return super::super::core::mpctx::copied("inverse", Args::new(vec![positive], vec![]));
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
