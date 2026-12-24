//! Functions around the matrices that are asked for by name: `sparsetools`,
//! the pivot search, the rules of `MatMul` and `BlockMatrix`, and the
//! dispatching `add` and `mul`.

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::matrices::expressions::{self as mex, blockmatrix, matmul};
use crate::matrices::{Mat, MatClass, determinant, simp};
use crate::numbers::s;
use crate::ops;

use super::eval::{Args, index, sympify_expr, sympify_strict, type_error};
use super::matobj::{self, matrix, sequence, wrap};
use super::pyobj::Obj;

fn int(i: usize) -> Obj {
    Obj::Int((i as i64).into())
}

fn small(o: &Obj) -> Option<i64> {
    index(o).and_then(|n| n.as_i64())
}

/// `SparseMatrix(rows, cols, smat)`.
fn sparse(size: [Obj; 2], smat: Vec<((i64, i64), Obj)>) -> Mat {
    let dict = smat
        .into_iter()
        .map(|((i, j), v)| (Obj::tuple(vec![Obj::Int(i.into()), Obj::Int(j.into())]), v))
        .collect();
    let [r, c] = size;
    let mut pos = vec![r];
    if !matches!(c, Obj::None) {
        pos.push(c);
    }
    pos.push(Obj::Dict(std::rc::Rc::new(std::cell::RefCell::new(dict))));
    let m = matobj::new(MatClass::Sparse, Args::new(pos, vec![]));
    matrix(&m).expect("a matrix")
}

/// `banded(*args, **kwargs)`.
fn banded(mut args: Args) -> Mat {
    let bad = || -> ! {
        type_error("unrecognized input to banded: expecting [[row,] col,] {int: value}")
    };
    let as_int = |o: &Obj| small(o).unwrap_or_else(|| bad());
    let Some(Obj::Dict(bands)) = args.pos.last().cloned() else {
        bad();
    };
    let given = |o: Option<Obj>| match o {
        None | Some(Obj::None) => None,
        Some(o) => Some(as_int(&o)),
    };
    let (rows, cols) = match args.pos.as_slice() {
        [_] => (given(args.take("rows")), given(args.take("cols"))),
        [n, _] => (Some(as_int(n)), Some(as_int(n))),
        [r, c, _] => (Some(as_int(r)), Some(as_int(c))),
        _ => bad(),
    };
    let bands: Vec<(i64, Obj)> = bands
        .borrow()
        .iter()
        .map(|(k, v)| (as_int(k), v.clone()))
        .collect();
    build_banded(rows, cols, bands)
}

type Smat = Vec<((i64, i64), Obj)>;

fn put(smat: &mut Smat, at: (i64, i64), v: Obj) {
    match smat.iter_mut().find(|(k, _)| *k == at) {
        Some((_, old)) => *old = v,
        None => smat.push((at, v)),
    }
}

fn build_banded(mut rows: Option<i64>, mut cols: Option<i64>, bands: Vec<(i64, Obj)>) -> Mat {
    let rc = |d: i64| if d < 0 { (-d, 0) } else { (0, d) };
    let block = |o: &Obj| {
        let m = matobj::new(MatClass::Sparse, Args::new(vec![o.clone()], vec![]));
        matrix(&m).expect("a matrix")
    };
    let value_error = |t: &str| -> ! { raise(ErrorKind::ValueError, t.to_string()) };
    let mut smat: Smat = Vec::new(); // the entries, by place
    let mut undone = Vec::new();
    let tba = Obj::Expr(crate::symbol::dummy(None, &[])); // first cell of the diagonal
    for (d, v) in bands {
        let (mut r, mut c) = rc(d);
        match &v {
            Obj::List(_) | Obj::Tuple(_) => {
                let mut extra = 0;
                for (i, vi) in sequence(&v).expect("a sequence").iter().enumerate() {
                    let i = i as i64 + extra;
                    if sequence(vi).is_some() {
                        let m = block(vi);
                        extra += m.rows().min(m.cols()) as i64 - 1;
                        put(&mut smat, (r + i, c + i), wrap(m));
                    } else {
                        put(&mut smat, (r + i, c + i), vi.clone());
                    }
                }
            }
            _ if sequence(&v).is_some() => {
                let m = block(&v);
                let (rv, cv) = (m.rows() as i64, m.cols() as i64);
                if rv == 0 || cv == 0 {
                    not_ported("banded with an empty matrix");
                }
                // (a size of 0 counts as not given)
                let size = |n: Option<i64>| n.filter(|n| *n != 0);
                let fit = |n: i64, by: i64| (n.div_euclid(by), n.rem_euclid(by) != 0);
                let (count, left) = match (size(rows), size(cols)) {
                    (Some(rows), Some(cols)) => {
                        let ((nr, xr), (nc, xc)) = (fit(rows - r, rv), fit(cols - c, cv));
                        (nr.min(nc), xr || xc)
                    }
                    (Some(rows), None) => fit(rows - r, rv),
                    (None, Some(cols)) => fit(cols - c, cv),
                    (None, None) => (1, false),
                };
                if left {
                    value_error("sequence does not fit an integral number of times in the matrix");
                }
                let j = rv.min(cv);
                for _ in 0..count {
                    put(&mut smat, (r, c), wrap(m.clone()));
                    r += j;
                    c += j;
                }
            }
            _ if v.truthy() => {
                put(&mut smat, (r, c), tba.clone());
                undone.push((d, v));
            }
            _ => {}
        }
    }
    let m = sparse([Obj::None, Obj::None], smat);
    let (needed_rows, needed_cols) = (m.rows() as i64, m.cols() as i64);
    if rows.is_some_and(|r| r < needed_rows) {
        value_error("Designated rows < needed");
    }
    if cols.is_some_and(|c| c < needed_cols) {
        value_error("Designated cols < needed");
    }
    match (rows, cols) {
        (None, None) => (rows, cols) = (Some(needed_rows), Some(needed_cols)),
        (Some(r), None) => cols = Some(r.max(needed_cols)),
        (None, Some(c)) => rows = Some(c.max(needed_rows)),
        _ => {}
    }
    let (rows, cols) = (rows.expect("set"), cols.expect("set"));
    let mut smat: Smat = m
        .todok()
        .into_iter()
        .map(|((i, j), e)| ((i as i64, j as i64), Obj::Expr(e)))
        .collect();
    for (d, v) in undone {
        if v.callable() {
            not_ported("banded with a function");
        }
        let (r, c) = rc(d);
        let v = Obj::Expr(sympify_expr(&v));
        let mut i = 0;
        while r + i < rows && c + i < cols {
            let at = (r + i, c + i);
            if let Some((_, old)) = smat.iter().find(|(k, _)| *k == at)
                && ![&tba, &v].iter().any(|x| super::eval::py_eq(old, x))
            {
                value_error("collision");
            }
            put(&mut smat, at, v.clone());
            i += 1;
        }
    }
    sparse([Obj::Int(rows.into()), Obj::Int(cols.into())], smat)
}

/// `_eval_matrix_exp_jblock()`, or `_eval_matrix_log_jblock()`.
pub(super) fn jordan_block_function(m: &Mat, log: bool) -> Mat {
    use crate::functions as f;
    use crate::ops;
    let size = m.rows();
    let l = m.get(0, 0);
    let bands = (0..size).map(|i| {
        let n = Expr::integer(i as i64);
        let e = if !log {
            ops::div(&f::exp(&l), &f::call(C::Factorial, vec![n]))
        } else if i == 0 {
            f::log(&l)
        } else {
            // -(-l)**(-i) / i
            let p = ops::pow(&ops::neg(&l), &ops::neg(&n));
            ops::div(&ops::neg(&p), &n)
        };
        (i as i64, Obj::Expr(e))
    });
    if log && l.is_zero() == Some(true) {
        raise(
            ErrorKind::MatrixError,
            "Could not take logarithm or reciprocal for the given eigenvalue",
        );
    }
    let n = Some(size as i64);
    build_banded(n, n, bands.collect()).convert(m.cls)
}

/// The functions of `sympy.matrices` that [`matobj`] and
/// [`super::routes_matrices`] do not know.
/// `linear_eq_to_matrix(equations, *symbols)`: `(A, b)` with
/// `A*symbols == b`.
fn linear_eq_to_matrix(mut args: Args) -> Obj {
    args.no_more_keywords();
    if args.pos.is_empty() {
        type_error("linear_eq_to_matrix() missing 1 required positional argument: 'equations'");
    }
    let equations = args.pos.remove(0);
    let value_error = |t: &str| -> ! { raise(ErrorKind::ValueError, t.to_string()) };
    let symbols = match args.pos.first() {
        None => value_error("Symbols must be given, for which coefficients are to be found."),
        Some(Obj::Set(_)) => {
            type_error("Unordered 'set' type is not supported as input for symbols.")
        }
        Some(first) => sequence(first).unwrap_or_else(|| args.pos.clone()),
    };
    let symbols: Vec<Expr> = symbols.iter().map(sympify_expr).collect();
    if (1..symbols.len()).any(|i| symbols[..i].contains(&symbols[i])) {
        value_error("Symbols must be unique");
    }
    let equations: Vec<Expr> = match (sequence(&equations), &equations) {
        (Some(v), _) => v.iter().map(sympify_expr).collect(),
        (None, one) => match super::eval::sympify(one) {
            Obj::Expr(e) if e.is_a(Tag::Expr) || e.is_cls(C::Equality) => vec![e],
            _ => value_error("Equation(s) must be given as a sequence, Expr, Eq or Matrix."),
        },
    };
    let (mut a, mut b) = (Vec::new(), Vec::new());
    for e in &equations {
        let Some(mut row) = crate::linear::linear_coeffs(e, &symbols) else {
            raise(
                ErrorKind::NonlinearError,
                format!("nonlinear in the symbols: {e}"),
            )
        };
        b.push(ops::neg(&row.pop().expect("the constant term")));
        a.extend(row);
    }
    let new =
        |cols: usize, flat: Vec<Expr>| wrap(Mat::new(MatClass::Dense, equations.len(), cols, flat));
    Obj::tuple(vec![new(symbols.len(), a), new(1, b)])
}

pub(super) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    if target == "sympy.solvers.solveset.linear_eq_to_matrix" {
        return Ok(linear_eq_to_matrix(args));
    }
    let Some(path) = target
        .strip_prefix("sympy.matrices.")
        .or_else(|| target.strip_prefix("sympy.core."))
        .or_else(|| target.strip_prefix("sympy.strategies."))
    else {
        return Err(args);
    };
    let rule: fn(&Expr) -> Expr = match path {
        "expressions.blockmatrix.bc_matadd" => blockmatrix::bc_matadd,
        "expressions.blockmatrix.bc_block_plus_ident" => blockmatrix::bc_block_plus_ident,
        "expressions.blockmatrix.bc_dist" => blockmatrix::bc_dist,
        "expressions.blockmatrix.bc_matmul" => blockmatrix::bc_matmul,
        "expressions.blockmatrix.bc_transpose" => blockmatrix::bc_transpose,
        "expressions.blockmatrix.bc_inverse" => blockmatrix::bc_inverse,
        "expressions.blockmatrix.reblock_2x2" => blockmatrix::reblock_2x2,
        "expressions.matmul.any_zeros" => matmul::any_zeros,
        "expressions.matmul.remove_ids" => matmul::remove_ids,
        "expressions.matmul.combine_powers" => matmul::combine_powers,
        "expressions.matmul.factor_in_front" => matmul::factor_in_front,
        "rl.unpack" => |e| {
            if let [one] = e.args() {
                one.clone()
            } else {
                e.clone()
            }
        },
        "expressions.matmul.only_squares" => {
            args.no_more_keywords();
            let v: Vec<Expr> = args.pos.iter().map(sympify_expr).collect();
            let v = matmul::only_squares(&v);
            return Ok(Obj::list(v.into_iter().map(Obj::Expr).collect()));
        }
        "sparsetools.banded" => return Ok(wrap(banded(args))),
        "sparsetools._doktocsr" => {
            let [m] = args.bind(["dok"], 1);
            let m = matrix(&m.expect("required")).unwrap_or_else(|| type_error("not a matrix"));
            let entries = m.row_list();
            let first = entries.first().map_or(0, |e| e.0);
            let mut starts = vec![0; first + 1];
            for (i, w) in entries.windows(2).enumerate() {
                starts.extend(std::iter::repeat_n(i + 1, w[1].0 - w[0].0));
            }
            if entries.is_empty() {
                // zip(*[]) gives nothing to unpack
                raise(ErrorKind::ValueError, "not enough values to unpack");
            }
            let left = (m.rows() + 1).saturating_sub(starts.len());
            starts.extend(std::iter::repeat_n(entries.len(), left));
            let ints = |v: Vec<usize>| Obj::list(v.into_iter().map(int).collect());
            return Ok(Obj::list(vec![
                Obj::list(entries.iter().map(|e| Obj::Expr(e.2.clone())).collect()),
                ints(entries.iter().map(|e| e.1).collect()),
                ints(starts),
                ints(vec![m.rows(), m.cols()]),
            ]));
        }
        "sparsetools._csrtodok" => {
            let [csr] = args.bind(["csr"], 1);
            let parts = sequence(&csr.expect("required")).expect("a sequence");
            let part = |i: usize| sequence(&parts[i]).expect("a sequence");
            let (a, ja, ia, shape) = (part(0), part(1), part(2), part(3));
            let at = |o: &Obj| small(o).expect("an index");
            let mut smat: Smat = Vec::new();
            for (i, w) in ia.windows(2).enumerate() {
                for k in at(&w[0])..at(&w[1]) {
                    let k = k as usize;
                    put(&mut smat, (i as i64, at(&ja[k])), a[k].clone());
                }
            }
            return Ok(wrap(sparse([shape[0].clone(), shape[1].clone()], smat)));
        }
        "matrixbase.classof" => {
            let [a, b] = args.bind(["A", "B"], 2);
            let (Some(a), Some(b)) = (matrix(&a.expect("one")), matrix(&b.expect("one"))) else {
                type_error("Incompatible classes");
            };
            return Ok(matobj::class_obj(a.cls.of(b.cls)));
        }
        "determinant._find_reasonable_pivot_naive" if args.pos.len() == 1 => {
            if !args.kw.is_empty() {
                not_ported("_find_reasonable_pivot_naive with a function");
            }
            let col = matrix(&args.pos[0])
                .map(|m| m.flat())
                .unwrap_or_else(|| not_ported("the pivot of what is no matrix"));
            let p = determinant::find_reasonable_pivot_naive(&col, &simp::iszero);
            let (i, v) =
                p.at.map_or((Obj::None, Obj::None), |(i, v)| (int(i), Obj::Expr(v)));
            return Ok(Obj::tuple(vec![
                i,
                v,
                Obj::Bool(p.assumed_nonzero),
                Obj::list(vec![]),
            ]));
        }
        "add.add" | "mul.mul" => {
            let given = args.take("evaluate").map(|v| v.truthy());
            let evaluate = given.unwrap_or(true);
            if !args.kw.is_empty() {
                return Err(args);
            }
            let v: Vec<Expr> = args.pos.iter().map(sympify_strict).collect();
            let any = v.iter().any(mex::is_matrix);
            return Ok(Obj::Expr(match (path, any) {
                ("add.add", true) if given == Some(true) => {
                    mex::matadd::canonicalize(&mex::mat_add(v))
                }
                ("mul.mul", true) if given == Some(true) => matmul::canonicalize(&mex::mat_mul(v)),
                ("add.add", true) => mex::mat_add(v),
                ("mul.mul", true) => mex::mat_mul(v),
                ("add.add", false) => crate::add::add_with(v, evaluate),
                _ => crate::mul::mul_with(v, evaluate),
            }));
        }
        _ => return Err(args),
    };
    let [e] = args.bind(["expr"], 1);
    Ok(Obj::Expr(rule(&sympify_expr(&e.expect("required")))))
}

/// `self.dual()`.
pub(super) fn dual(m: &Mat) -> Mat {
    let n = m.rows();
    let mut work = Mat::from_fn(MatClass::Dense, n, n, |_, _| s::zero());
    if m.is_symmetric(true) {
        return work;
    }
    let sign = |at: [usize; 4]| {
        let at = at.iter().map(|i| Expr::integer(*i as i64)).collect();
        crate::functions::call(C::LeviCivita, at)
    };
    let term = |acum: &Expr, at: [usize; 4], e: Expr| ops::add(acum, &ops::mul(&sign(at), &e));
    let entry = |i: usize, j: usize| {
        if j >= m.cols() {
            raise(ErrorKind::IndexError, format!("Index out of range: a[{j}]"));
        }
        m.get(i, j)
    };
    for i in 1..n {
        for j in 1..n {
            let acum = (1..n).fold(s::zero(), |a, k| term(&a, [i, j, 0, k], entry(0, k)));
            work.set(i, j, acum.clone());
            work.set(j, i, ops::neg(&acum));
        }
    }
    for l in 1..n {
        let mut acum = s::zero();
        for a in 1..n {
            for b in 1..n {
                acum = term(&acum, [0, l, a, b], entry(a, b));
            }
        }
        let acum = ops::div(&acum, &Expr::integer(2));
        work.set(0, l, ops::neg(&acum));
        work.set(l, 0, acum);
    }
    work
}

/// `diag(1, 1, -1, -1)`: `mgamma(0)`.
pub(super) fn gamma0() -> Mat {
    Mat::from_fn(MatClass::Dense, 4, 4, |i, j| {
        if i != j {
            s::zero()
        } else if i < 2 {
            s::one()
        } else {
            s::negative_one()
        }
    })
}
