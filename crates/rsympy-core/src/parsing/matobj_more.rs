//! More methods and attributes of the explicit matrices, which
//! [`super::matobj`] asks for what it does not know: definiteness,
//! bidiagonal forms, decompositions by components, and the functions
//! (`iszerofunc=`, `simplify=`) that the methods take.

use std::cell::RefCell;
use std::rc::Rc;

use rsympy_num::{Int, PyRandom};

use crate::combinatorics::perm;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::matrices::expressions::{self as mex, blockmatrix};
use crate::matrices::{Mat, MatClass, determinant, reductions, simp};
use crate::numbers::s;

use super::dispatch;
use super::eval::{self, Args, index, sympify_expr, type_error};
use super::matobj::{self, matrix, wrap};
use super::namespace;
use super::objects::RANDOM;
use super::pyobj::Obj;

/// An `iszerofunc`.
pub(super) type ZeroFn = Box<dyn Fn(&Expr) -> Option<bool>>;
/// A `simpfunc`.
pub(super) type SimpFn = Box<dyn Fn(&Expr) -> Expr>;

pub(super) fn is_entry(o: &Obj, target: &str) -> bool {
    matches!(o, Obj::Entry(e) if e.target == target)
}

/// `simplify`, or the `_simplify` of the matrices, which calls it.
fn is_simplify(f: &Obj) -> bool {
    is_entry(f, "sympy.simplify.simplify.simplify")
        || is_entry(f, "sympy.matrices.utilities._simplify")
}

/// The function `iszerofunc=` names, or `None` for the default.
pub(super) fn zero_function(o: Option<Obj>) -> Option<ZeroFn> {
    let f = o.filter(|o| !matches!(o, Obj::None))?;
    if is_entry(&f, "sympy.matrices.utilities._iszero") {
        return None;
    }
    if is_entry(&f, "sympy.matrices.utilities._is_zero_after_expand_mul") {
        return Some(Box::new(simp::is_zero_after_expand_mul));
    }
    Some(Box::new(move |e| {
        match eval::call(&f, vec![Obj::Expr(e.clone())], vec![]) {
            Obj::None => None,
            o => Some(o.truthy()),
        }
    }))
}

/// The function given to `det(iszerofunc=)`.
pub(super) fn given_zero_function(o: Option<Obj>) -> Option<ZeroFn> {
    match o {
        Some(o) if is_entry(&o, "sympy.matrices.utilities._iszero") => Some(Box::new(simp::iszero)),
        o => zero_function(o),
    }
}

/// The function `simplify=` names: only Python's functions count, and
/// anything else is the ordinary `simplify`.
pub(super) fn simplify_function(o: Option<Obj>) -> SimpFn {
    match o {
        Some(f @ Obj::Lambda(_)) => call_simplify(f),
        Some(Obj::Entry(e)) if e.kind == namespace::NsKind::Callable => {
            call_simplify(Obj::Entry(e))
        }
        _ => Box::new(simp::simplify),
    }
}

/// `simpfunc=`: `None`, or any function.
pub(super) fn optional_function(o: Option<Obj>) -> Option<SimpFn> {
    let f = o.filter(|o| !matches!(o, Obj::None))?;
    Some(call_simplify(f))
}

fn call_simplify(f: Obj) -> SimpFn {
    if is_simplify(&f) {
        return Box::new(simp::simplify);
    }
    Box::new(move |e| sympify_expr(&eval::call(&f, vec![Obj::Expr(e.clone())], vec![])))
}

/// `iszerofunc=` where the default is `_iszero`.
pub(super) fn iszero(o: Option<Obj>) -> ZeroFn {
    zero_function(o).unwrap_or_else(|| Box::new(simp::iszero))
}

fn fuzzy(b: Option<bool>) -> Obj {
    b.map_or(Obj::None, Obj::Bool)
}

/// The attributes only this file knows.
pub(super) fn attribute(m: &Mat, name: &str) -> Option<Obj> {
    Some(match name {
        "is_positive_definite" => fuzzy(m.is_positive_definite()),
        "is_positive_semidefinite" => fuzzy(m.is_positive_semidefinite()),
        "is_negative_definite" => fuzzy(m.neg().is_positive_definite()),
        "is_negative_semidefinite" => fuzzy(m.neg().is_positive_semidefinite()),
        "_mat" if !m.cls.is_sparse() => {
            crate::ctx::warn_deprecated();
            Obj::list(m.flat().into_iter().map(Obj::Expr).collect())
        }
        "_smat" if m.cls.is_sparse() => {
            crate::ctx::warn_deprecated();
            let at = |i: usize, j: usize| [i, j].map(|n| Obj::Int((n as i64).into())).to_vec();
            let items = (m.todok().into_iter())
                .map(|((i, j), e)| (Obj::tuple(at(i, j)), Obj::Expr(e)))
                .collect();
            Obj::Dict(Rc::new(RefCell::new(items)))
        }
        _ => return None,
    })
}

const METHODS: [&str; 21] = [
    "__getitem__",
    "__matmul__",
    "__rmatmul__",
    "__setitem__",
    "_eval_Abs",
    "_eval_det_bareiss",
    "_eval_det_berkowitz",
    "_eval_det_bird",
    "_eval_det_laplace",
    "_eval_det_lu",
    "_eval_determinant",
    "_eval_matrix_mul",
    "_eval_matrix_rmul",
    "_eval_scalar_mul",
    "_eval_scalar_rmul",
    "bidiagonal_decomposition",
    "bidiagonalize",
    "companion",
    "connected_components_decomposition",
    "strongly_connected_components_decomposition",
    "table",
];

pub(super) fn has_method(name: &str) -> bool {
    METHODS.contains(&name)
}

/// `upper=`, which only `True` and `False` are.
fn upper(args: &mut Args) -> bool {
    let [upper] = args.bind(["upper"], 0);
    match upper {
        None => true,
        Some(Obj::Bool(b)) => b,
        Some(_) => raise(ErrorKind::ValueError, "upper must be a boolean"),
    }
}

/// `Permutation(flatten(blocks))` as a matrix, and the blocks `at(i, j)` of
/// the permuted matrix.
fn permutation_matrix(blocks: &[Vec<usize>]) -> Expr {
    let p = perm::permutation(blocks.concat());
    mex::try_construct(C::PermutationMatrix, vec![p]).expect("a class")
}

/// `m.table(printer, rowstart, rowend, rowsep, colsep, align)`.
fn table(m: &Mat, mut args: Args) -> Obj {
    let names = ["printer", "rowstart", "rowend", "rowsep", "colsep", "align"];
    let [printer, options @ ..] = args.bind(names, 1);
    let printer = printer.expect("required");
    if m.rows() == 0 || m.cols() == 0 {
        return Obj::str("[]");
    }
    let mut defaults = ["[", "]", "\n", ", ", "right"].into_iter();
    let [rowstart, rowend, rowsep, colsep, align] = options.map(|o| {
        let default = defaults.next().expect("five");
        match o {
            None => default.to_string(),
            Some(Obj::Str(s)) => s.to_string(),
            Some(_) => not_ported("Matrix.table with these options"),
        }
    });
    let mut rows: Vec<Vec<String>> = (0..m.rows())
        .map(|i| {
            (0..m.cols())
                .map(|j| {
                    let args = vec![Obj::Expr(m.get(i, j))];
                    match super::dispatch::method(&printer, "_print", args, vec![]) {
                        Obj::Str(s) => s.to_string(),
                        _ => not_ported("a printer that gives no text"),
                    }
                })
                .collect()
        })
        .collect();
    let widths: Vec<usize> = (0..m.cols())
        .map(|j| rows.iter().map(|r| r[j].chars().count()).max().unwrap_or(0))
        .collect();
    for row in &mut rows {
        for (s, width) in row.iter_mut().zip(&widths) {
            let room = width - s.chars().count();
            let left = match align.as_str() {
                "left" | "<" => 0,
                "right" | ">" => room,
                // (Python's `str.center`)
                "center" | "^" => room / 2 + (room & width & 1),
                _ => raise(ErrorKind::KeyError, "align"),
            };
            *s = format!("{}{s}{}", " ".repeat(left), " ".repeat(room - left));
        }
    }
    let rows: Vec<String> = rows
        .iter()
        .map(|r| format!("{rowstart}{}{rowend}", r.join(&colsep)))
        .collect();
    Obj::str(&rows.join(&rowsep))
}

/// The methods only this file knows.
pub(super) fn method(o: &Obj, m: &Mat, name: &str, mut args: Args) -> Obj {
    let expr = Obj::Expr;
    let mats = |v: [Mat; 3]| Obj::tuple(v.into_iter().map(wrap).collect());
    let pair = |a: Expr, b: Expr| Obj::tuple(vec![expr(a), expr(b)]);
    match name {
        "__matmul__" | "__rmatmul__" => {
            let [other] = args.bind(["other"], 1);
            let other = other.expect("required");
            if !matobj::is_matrix(&other) {
                return Obj::Entry(namespace::builtin("NotImplemented").expect("a builtin"));
            }
            let (a, b) = if name == "__matmul__" {
                (o, &other)
            } else {
                (&other, o)
            };
            matobj::binop(super::ast::Kind::MatMult, a, b)
        }
        "__getitem__" => {
            let [key] = args.bind(["key"], 1);
            matobj::subscript(o, &key.expect("required"))
        }
        "__setitem__" => {
            let [key, value] = args.bind(["key", "value"], 2);
            matobj::set_item(o, &key.expect("required"), &value.expect("required"));
            Obj::None
        }
        "_eval_Abs" => {
            args.bind::<0>([], 0);
            wrap(m.abs())
        }
        "_eval_matrix_mul" | "_eval_scalar_mul" | "_eval_scalar_rmul" => {
            let [other] = args.bind(["other"], 1);
            let other = other.expect("required");
            let (a, b) = match name {
                "_eval_scalar_rmul" => (&other, o),
                _ => (o, &other),
            };
            matobj::binop(super::ast::Kind::Mult, a, b)
        }
        // self._new(other.rows, self.cols, entry)
        "_eval_matrix_rmul" => {
            let [other] = args.bind(["other"], 1);
            let made = matobj::binop(super::ast::Kind::Mult, &other.expect("required"), o);
            wrap(matobj::matrix(&made).expect("a matrix").convert(m.cls))
        }
        "_eval_det_bareiss" => {
            let [z] = args.bind(["iszerofunc"], 0);
            let z = zero_function(z).unwrap_or_else(|| Box::new(simp::is_zero_after_expand_mul));
            expr(m.det_bareiss_with(&z))
        }
        "_eval_det_lu" => {
            let [z, simpfunc] = args.bind(["iszerofunc", "simpfunc"], 0);
            let simpfunc = optional_function(simpfunc);
            expr(m.det_lu_with(&iszero(z), simpfunc.as_deref()))
        }
        "_eval_det_berkowitz" | "_eval_det_bird" | "_eval_det_laplace" | "_eval_determinant" => {
            args.bind::<0>([], 0);
            expr(match name {
                "_eval_det_berkowitz" => m.det_berkowitz(),
                "_eval_det_bird" => m.det_bird(),
                "_eval_det_laplace" => m.det_laplace(),
                _ => m.det("bareiss"),
            })
        }
        "bidiagonalize" => wrap(m.bidiagonalize(upper(&mut args))),
        "bidiagonal_decomposition" => mats(m.bidiagonal_decomposition(upper(&mut args))),
        "companion" => {
            let [p] = args.bind(["poly"], 1);
            companion(m.cls, &p.expect("required"))
        }
        "connected_components_decomposition" => {
            args.bind::<0>([], 0);
            let blocks = m.connected_components();
            let part = |b: &Vec<usize>| m.extract(b, b).as_immutable().to_expr();
            let v = blocks.iter().map(part).collect();
            let b = mex::try_construct(C::BlockDiagMatrix, v).expect("a class");
            pair(permutation_matrix(&blocks), b)
        }
        "strongly_connected_components_decomposition" => {
            let [lower] = args.bind(["lower"], 0);
            let mut blocks = m.strongly_connected_components();
            if lower.is_some_and(|v| !v.truthy()) {
                blocks.reverse();
            }
            let part = |a, b| m.extract(a, b).as_immutable().to_expr();
            let rows = (blocks.iter())
                .map(|a| blocks.iter().map(|b| part(a, b)).collect())
                .collect();
            pair(permutation_matrix(&blocks), blockmatrix::from_rows(rows))
        }
        "table" => table(m, args),
        _ => not_ported(format!("the method {name} of a matrix")),
    }
}

/// `cls.companion(poly)`.
pub(super) fn companion(cls: MatClass, p: &Obj) -> Obj {
    wrap(mex::named::companion_matrix(cls, &sympify_expr(p)))
}

/// The functions behind the methods, by their own names; gives the
/// arguments back if `target` is none of them.
pub(super) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    if let Some(name) = target.strip_prefix("sympy.matrices.matrixbase.MatrixBase.") {
        // MatrixBase.name(M, ...)
        let Some(m) = args.pos.first().and_then(matrix) else {
            return Err(args);
        };
        if !has_method(name) {
            return Err(args);
        }
        let o = args.pos.remove(0);
        return Ok(method(&o, &m, name, args));
    }
    let known = match target {
        "sympy.matrices.dense.randMatrix" => return Ok(rand_matrix(args)),
        "sympy.matrices.utilities._simplify" => {
            let [e] = args.bind(["expr"], 1);
            let e = sympify_expr(&e.expect("required"));
            return Ok(Obj::Expr(simp::simplify(&e)));
        }
        "sympy.matrices.matrixbase.DeferredVector" => {
            let Some(Obj::Str(name)) = args.pos.first() else {
                return Err(args);
            };
            let facts = super::eval::assumptions(&args.kw);
            return Ok(Obj::Expr(crate::symbol::deferred_vector(name, &facts)));
        }
        "sympy.matrices.eigen._is_positive_semidefinite_cholesky" => {
            Mat::is_positive_semidefinite_cholesky
        }
        "sympy.matrices.eigen._is_positive_definite_GE" => Mat::is_positive_definite_ge,
        "sympy.matrices.determinant._find_reasonable_pivot"
        | "sympy.matrices.determinant._find_reasonable_pivot_naive" => {
            return Ok(find_pivot(target.ends_with("_naive"), args));
        }
        _ => return Err(args),
    };
    let [m] = args.bind(["M"], 1);
    let Some(m) = matrix(&m.expect("required")) else {
        type_error("not a matrix");
    };
    Ok(fuzzy(known(&m)))
}

/// `randMatrix(r, c, min, max, seed, symmetric, percent, prng)`.
fn rand_matrix(mut args: Args) -> Obj {
    let [r, c, min, max, seed, symmetric, percent, prng] = args.bind(
        [
            "r",
            "c",
            "min",
            "max",
            "seed",
            "symmetric",
            "percent",
            "prng",
        ],
        1,
    );
    let given = |o: Option<Obj>| o.filter(|o| !matches!(o, Obj::None));
    let int = |o: Obj| index(&o).unwrap_or_else(|| not_ported("randMatrix with such an argument"));
    let size = |o: Obj| match int(o).as_usize() {
        Some(n) => n,
        None => not_ported("randMatrix of this size"),
    };
    let prng = given(prng).filter(Obj::truthy);
    // (an object with a `sample` and a `randint` of its own)
    let other = prng
        .clone()
        .filter(|p| !matches!(p, Obj::Inst(i) if i.is(RANDOM)));
    let ask = |p: &Obj, name: &str, args: Vec<Obj>| dispatch::method(p, name, args, vec![]);
    let rows = size(r.expect("required"));
    let cols = given(c).map_or(rows, size);
    let symmetric = symmetric.is_some_and(|s| s.truthy());
    if symmetric && rows != cols {
        raise(
            ErrorKind::ValueError,
            format!("For symmetric matrices, r must equal c, but {rows} != {cols}"),
        );
    }
    let mut rng = match (&prng, given(seed)) {
        (Some(p), _) if other.is_none() => generator(p),
        (None, Some(seed)) => PyRandom::new(&int(seed)),
        _ => crate::ctx::with_py_random(|rng| {
            // (`prng = prng or random.Random(seed)`, which starts anywhere)
            PyRandom::new(&rng.getrandbits(64))
        }),
    };
    let (min, max) = (min.map_or(0.into(), int), max.map_or(99.into(), int));
    rsympy_num::limit::room_of::<usize>(rows.saturating_mul(cols));
    let mut places: Vec<usize> = (0..rows * cols).collect();
    let percent = percent.map_or(100.into(), int);
    if percent != Int::from(100) {
        let k = (&Int::from(places.len() as i64) * &percent)
            .floor_div(&100.into())
            .expect("not zero");
        let picked = match &other {
            Some(p) => {
                let all = Obj::list(
                    places
                        .iter()
                        .map(|i| Obj::Int((*i as i64).into()))
                        .collect(),
                );
                let picked = dispatch::iterate(&ask(p, "sample", vec![all, Obj::Int(k)]));
                Some(picked.into_iter().map(size).collect())
            }
            None => k.as_usize().and_then(|k| rng.sample(places.len(), k)),
        };
        places = picked.unwrap_or_else(|| {
            let message = "Sample larger than population or is negative";
            raise(ErrorKind::ValueError, message)
        });
    }
    let mut m = Mat::from_fn(MatClass::Dense, rows, cols, |_, _| s::zero());
    for at in places {
        let (i, j) = (at / cols, at % cols);
        if symmetric && i > j {
            continue;
        }
        let n = match &other {
            Some(p) => {
                let limits = vec![Obj::Int(min.clone()), Obj::Int(max.clone())];
                Expr::integer(int(ask(p, "randint", limits)))
            }
            None => match rng.randint(&min, &max) {
                Ok(n) => Expr::integer(n),
                Err(_) => raise(ErrorKind::ValueError, "empty range for randrange()"),
            },
        };
        if symmetric {
            m.set(j, i, n.clone());
        }
        m.set(i, j, n);
    }
    if other.is_none()
        && let Some(Obj::Inst(p)) = prng
    {
        // (it goes on from here the next time)
        let words = rng.state().into_iter().map(|w| Obj::Int(w.into()));
        let words = Obj::tuple(words.collect());
        p.set_base(Obj::tuple(vec![Obj::Int(3.into()), words, Obj::None]));
    }
    wrap(m)
}

/// A `random.Random` in its state.
fn generator(p: &Obj) -> PyRandom {
    let Obj::Inst(p) = p else {
        unreachable!("a random.Random")
    };
    let state = p.args();
    let words = match state.get(1) {
        Some(Obj::Tuple(w)) => w.iter().map(|w| index(w)?.as_u32()).collect(),
        _ => None,
    };
    words
        .and_then(|w: Vec<u32>| PyRandom::from_state(&w))
        .expect("the state of a random.Random")
}

/// `_find_reasonable_pivot(col, iszerofunc, simpfunc)`, or the naive one.
fn find_pivot(naive: bool, mut args: Args) -> Obj {
    let [col, z, simpfunc] = args.bind(["col", "iszerofunc", "simpfunc"], 1);
    let col = col.expect("required");
    let col: Vec<Expr> = match matrix(&col) {
        Some(m) => m.flat(),
        None => super::dispatch::iterate(&col)
            .iter()
            .map(sympify_expr)
            .collect(),
    };
    let z = iszero(z);
    let p = if naive {
        let simpfunc = optional_function(simpfunc);
        determinant::find_reasonable_pivot_naive(&col, &z, simpfunc.as_deref())
    } else {
        let simpfunc = optional_function(simpfunc);
        let simpfunc = simpfunc.as_deref().unwrap_or(reductions::SIMPLIFY);
        determinant::find_reasonable_pivot(&col, &z, simpfunc)
    };
    let int = |i: usize| Obj::Int((i as i64).into());
    let (i, v) =
        p.at.map_or((Obj::None, Obj::None), |(i, v)| (int(i), Obj::Expr(v)));
    let new = p.newly_determined.into_iter();
    let new = new.map(|(i, e)| Obj::tuple(vec![int(i), Obj::Expr(e)]));
    Obj::tuple(vec![
        i,
        v,
        Obj::Bool(p.assumed_nonzero),
        Obj::list(new.collect()),
    ])
}
