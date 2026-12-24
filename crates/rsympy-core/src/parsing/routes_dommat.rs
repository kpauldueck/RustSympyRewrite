//! The objects of `sympy.polys.matrices` in the evaluator (`DomainMatrix`,
//! `DDM`, `SDM`, `DomainScalar`) and the functions of its modules.
//!
//! An element has the type of its domain here. Python lets a matrix over QQ
//! hold an `int`; that raises `NotPortedYet`.

use std::cell::RefCell;
use std::rc::Rc;

use rsympy_num::{Int, Rational};
use rsympy_poly::{Dom, El};

use super::areas::Area;
use super::ast::Kind;
use super::dispatch;
use super::eval::{self, Args, type_error};
use super::matobj;
use super::polyobj::{convert, elem, own_domain};
use super::pyobj::Obj;
use crate::error::{ErrorKind, catch_any, not_ported, raise};
use crate::expr::Expr;
use crate::matrices::{Mat, MatClass};
use crate::polys::constructor::construct_domain;
use crate::polys::domains::{ex_el, name as domain_name, to_sympy};
use crate::polys::matrices::sdm::Rows;
use crate::polys::matrices::{
    DDM, DomainMatrix, SDM, ddm, eigen, is_truthy, linsolve, normalforms, sdm,
};
use crate::polys::options::{Keywords, Options};
use crate::py::PyDict;

/// One of the objects.
#[derive(Clone, Debug)]
pub enum DomObj {
    Matrix(DomainMatrix),
    Dense(DDM),
    Sparse(SDM),
    /// `DomainScalar(element, domain)`.
    Scalar(Dom, El),
}

use DomObj::{Dense, Matrix, Scalar, Sparse};

impl DomObj {
    pub const SCALAR: &str = "sympy.polys.matrices.domainscalar.DomainScalar";

    pub fn class(&self) -> &'static str {
        match self {
            Matrix(_) => "sympy.polys.matrices.domainmatrix.DomainMatrix",
            Dense(_) => "sympy.polys.matrices.ddm.DDM",
            Sparse(_) => "sympy.polys.matrices.sdm.SDM",
            Scalar(..) => DomObj::SCALAR,
        }
    }

    /// `bool(obj)`.
    pub fn truthy(&self) -> bool {
        match self {
            Matrix(_) => true,
            Dense(m) => m.rows > 0,
            Sparse(m) => !m.map.is_empty(),
            Scalar(k, e) => is_truthy(k, e),
        }
    }

    pub fn domain(&self) -> &Dom {
        match self {
            Matrix(m) => m.domain(),
            Dense(m) => &m.domain,
            Sparse(m) => &m.domain,
            Scalar(k, _) => k,
        }
    }
}

pub(crate) static AREA: Area = Area {
    call,
    call_object,
    method,
    attribute,
    binop,
    unary,
    eq,
    subscript,
    contains,
    iterate,
    ..Area::NONE
};

/// The object as a Python value.
pub fn wrap(o: DomObj) -> Obj {
    Obj::DomMat(Rc::new(RefCell::new(o)))
}

fn dm(m: DomainMatrix) -> Obj {
    wrap(Matrix(m))
}

fn dense(m: DDM) -> Obj {
    wrap(Dense(m))
}

fn sparse(m: SDM) -> Obj {
    wrap(Sparse(m))
}

fn ours(o: &Obj) -> Option<DomObj> {
    match o {
        Obj::DomMat(m) => Some(m.borrow().clone()),
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// reading arguments

fn required(o: Option<Obj>) -> Obj {
    o.expect("required")
}

fn given(o: Option<Obj>) -> Option<Obj> {
    o.filter(|o| !matches!(o, Obj::None))
}

fn domain(o: &Obj) -> Dom {
    match o {
        Obj::Domain(k) => k.clone(),
        o => not_ported(format!("a {} for a domain", eval::type_name(o))),
    }
}

/// An element that has the type of the elements of `k`.
fn el(k: &Dom, o: &Obj) -> El {
    match o {
        Obj::Int(n) if k.is_zz() => El::Int(n.clone()),
        Obj::Expr(e) if k.is_exraw() => ex_el(e),
        Obj::Elem(e) if e.0 == *k => e.1.clone(),
        o => not_ported(format!(
            "a {} as an element of {}",
            eval::type_name(o),
            domain_name(k)
        )),
    }
}

/// An entry of a new matrix over `k`: Python does not look at its type, so
/// that a matrix over QQ may hold an `int`, and one over ZZ a `PythonMPQ`.
/// Such a matrix is only compared and written here (see [`mixed`]).
fn entry(k: &Dom, o: &Obj) -> El {
    match o {
        Obj::Int(n) if *k == Dom::QQ => El::Int(n.clone()),
        Obj::Elem(e) if k.is_zz() && e.0 == Dom::QQ => e.1.clone(),
        o => el(k, o),
    }
}

/// Whether some entries are not of the domain's type.
fn mixed(o: &DomObj) -> bool {
    let odd = |k: &Dom, e: &El| match e {
        El::Int(_) => *k == Dom::QQ,
        El::Rat(_) => k.is_zz(),
        _ => false,
    };
    let ddm = |m: &DDM| m.list.iter().flatten().any(|e| odd(&m.domain, e));
    let sdm = |m: &SDM| (m.map.values()).any(|r| r.values().any(|e| odd(&m.domain, e)));
    match o {
        Matrix(m) => match &m.rep {
            crate::polys::matrices::Rep::Dense(m) => ddm(m),
            crate::polys::matrices::Rep::Sparse(m) => sdm(m),
        },
        Dense(m) => ddm(m),
        Sparse(m) => sdm(m),
        Scalar(k, e) => odd(k, e),
    }
}

/// The matrix over QQ with the entries of a matrix over ZZ which are all of
/// the type of QQ's.
fn all_rational(m: &SDM) -> Option<SDM> {
    let rational = |e: &El| matches!(e, El::Rat(_));
    if !m.domain.is_zz() || m.map.values().next().is_none() {
        return None;
    }
    if !m.map.values().all(|r| r.values().all(rational)) {
        return None;
    }
    let mut m = m.clone();
    m.domain = Dom::QQ;
    Some(m)
}

/// [`ours`], where Python would compute with the entries.
fn computed(o: &Obj) -> Option<DomObj> {
    let o = ours(o)?;
    if mixed(&o) {
        not_ported(format!(
            "a matrix over {} with entries of another type",
            domain_name(o.domain())
        ));
    }
    Some(o)
}

fn els(k: &Dom, o: &Obj) -> Vec<El> {
    dispatch::iterate(o).iter().map(|o| el(k, o)).collect()
}

/// A factor for the elements of `k`: an `int` too.
fn factor(k: &Dom, o: &Obj) -> El {
    match o {
        Obj::Int(n) => k.from_int(n),
        o => el(k, o),
    }
}

fn int(o: &Obj) -> i64 {
    match o {
        Obj::Int(n) => n
            .as_i64()
            .unwrap_or_else(|| raise(ErrorKind::IndexError, "cannot fit 'int'")),
        o => not_ported(format!("a {} as an index", eval::type_name(o))),
    }
}

fn number(n: usize) -> Obj {
    Obj::Int(Int::from(n as i64))
}

fn numbers(v: impl IntoIterator<Item = usize>) -> Obj {
    Obj::list(v.into_iter().map(number).collect())
}

fn pair(o: &Obj) -> (Obj, Obj) {
    match o {
        Obj::Tuple(_) | Obj::List(_) => {
            let v = dispatch::iterate(o);
            match <[Obj; 2]>::try_from(v) {
                Ok([a, b]) => (a, b),
                Err(_) => raise(ErrorKind::ValueError, "expected 2 values to unpack"),
            }
        }
        Obj::Int(_) | Obj::None | Obj::Bool(_) => type_error(format!(
            "cannot unpack non-iterable {} object",
            eval::type_name(o)
        )),
        o => not_ported(format!("a {} for a pair", eval::type_name(o))),
    }
}

fn size(o: &Obj) -> (usize, usize) {
    let (a, b) = pair(o);
    let n = |o: &Obj| {
        usize::try_from(int(o)).unwrap_or_else(|_| not_ported("a shape with negative numbers"))
    };
    (n(&a), n(&b))
}

/// A shape or one number for both sides.
fn square_or(o: &Obj) -> (usize, usize) {
    match o {
        Obj::Int(_) => {
            let n = usize::try_from(int(o)).unwrap_or(0);
            (n, n)
        }
        o => size(o),
    }
}

fn shape_obj((m, n): (usize, usize)) -> Obj {
    Obj::tuple(vec![number(m), number(n)])
}

fn indices(o: &Obj) -> Vec<i64> {
    dispatch::iterate(o).iter().map(int).collect()
}

/// `range(n)[slice]`.
fn places(o: &Obj, n: usize) -> Vec<usize> {
    match o {
        Obj::Slice(s) => matobj::slice_items(s, n),
        o => not_ported(format!("a {} for a slice", eval::type_name(o))),
    }
}

/// The rows of a list of lists, or a `DDM`, which is one.
fn row_lists(o: &Obj) -> Option<Vec<Vec<Obj>>> {
    match o {
        Obj::List(l) => (l.borrow().iter())
            .map(|r| match r {
                Obj::List(r) => Some(r.borrow().clone()),
                _ => None,
            })
            .collect(),
        Obj::DomMat(m) => match &*m.borrow() {
            Dense(m) => {
                let row = |r: &Vec<El>| r.iter().map(|e| elem(&m.domain, e.clone())).collect();
                Some(m.list.iter().map(row).collect())
            }
            _ => None,
        },
        _ => None,
    }
}

/// `DDM(rowslist, shape, domain)`.
fn new_ddm(rows: &Obj, shape: &Obj, k: &Dom) -> DDM {
    let Some(rows) = row_lists(rows) else {
        raise(
            ErrorKind::DMBadInputError,
            "rowslist must be a list of lists",
        );
    };
    let shape = size(shape);
    if rows.len() != shape.0 || rows.iter().any(|r| r.len() != shape.1) {
        raise(ErrorKind::DMBadInputError, "Inconsistent row-list/shape");
    }
    let row = |r: &Vec<Obj>| r.iter().map(|o| entry(k, o)).collect();
    DDM::new(rows.iter().map(row).collect(), shape, k)
}

/// The items of a dict, or of an `SDM`, which is one.
fn dict_items(o: &Obj) -> Vec<(Obj, Obj)> {
    match o {
        Obj::Dict(d) => d.borrow().clone(),
        Obj::DomMat(m) => match &*m.borrow() {
            Sparse(m) => sdm_items(m),
            _ => not_ported("a matrix for a dict"),
        },
        o => not_ported(format!("a {} for a dict", eval::type_name(o))),
    }
}

/// `{i: {j: element}}`, with the indices looked at against `shape`.
fn dod(o: &Obj, shape: (usize, usize), k: &Dom) -> Rows {
    let place = |o: &Obj, n: usize, what: &str| match usize::try_from(int(o)) {
        Ok(i) if i < n => i,
        _ => raise(ErrorKind::DMBadInputError, format!("{what} out of range")),
    };
    let items = dict_items(o);
    let rows: Vec<usize> = items
        .iter()
        .map(|(i, _)| place(i, shape.0, "Row"))
        .collect();
    let mut out = Rows::new();
    for (i, (_, row)) in rows.into_iter().zip(&items) {
        let row = dict_items(row);
        let row = row
            .iter()
            .map(|(j, e)| (place(j, shape.1, "Column"), entry(k, e)));
        out.insert(i, row.collect());
    }
    out
}

/// `{(i, j): element}`.
fn dok(o: &Obj, k: &Dom) -> Vec<((usize, usize), El)> {
    dict_items(o)
        .iter()
        .map(|(at, e)| (size(at), entry(k, e)))
        .collect()
}

fn matrix_of(o: &Obj) -> DomainMatrix {
    match computed(o) {
        Some(Matrix(m)) => m,
        _ => not_ported(format!("a {} for a DomainMatrix", eval::type_name(o))),
    }
}

fn ddm_of(o: &Obj) -> DDM {
    match computed(o) {
        Some(Dense(m)) => m,
        _ => not_ported(format!("a {} for a DDM", eval::type_name(o))),
    }
}

fn sdm_of(o: &Obj) -> SDM {
    match computed(o) {
        Some(Sparse(m)) => m,
        _ => not_ported(format!("a {} for an SDM", eval::type_name(o))),
    }
}

/// `(indices, shape)`, the data of `to_flat_nz`.
fn flat_data(o: &Obj) -> (Vec<(usize, usize)>, (usize, usize)) {
    let (places, shape) = pair(o);
    let places = dispatch::iterate(&places).iter().map(size).collect();
    (places, size(&shape))
}

fn text_arg(o: Option<Obj>) -> Option<String> {
    match given(o) {
        None => None,
        Some(Obj::Str(s)) => Some(s.to_string()),
        Some(o) => not_ported(format!("a {} for a name", eval::type_name(&o))),
    }
}

/// `delta` of the LLL algorithm.
fn delta(o: Option<Obj>) -> Rational {
    match o {
        None => Rational::new(Int::from(3), Int::from(4)).expect("not zero"),
        Some(o) => match own_domain(&o) {
            Some((_, El::Rat(q))) => q,
            Some((_, El::Int(n))) => Rational::from_int(n),
            _ => not_ported(format!("a {} for delta", eval::type_name(&o))),
        },
    }
}

/// `construct_domain(items, **opts)`.
fn choose(items: &[Expr], opts: &Keywords) -> (Dom, Vec<El>) {
    construct_domain(items, &Options::build(&[], opts))
}

// ---------------------------------------------------------------------------
// making results

fn el_list(k: &Dom, v: &[El]) -> Obj {
    Obj::list(v.iter().map(|e| elem(k, e.clone())).collect())
}

fn el_lists(k: &Dom, v: &[Vec<El>]) -> Obj {
    Obj::list(v.iter().map(|r| el_list(k, r)).collect())
}

fn dict(items: Vec<(Obj, Obj)>) -> Obj {
    Obj::Dict(Rc::new(RefCell::new(items)))
}

fn row_dict(k: &Dom, row: &sdm::Row) -> Obj {
    dict(
        row.iter()
            .map(|(j, e)| (number(*j), elem(k, e.clone())))
            .collect(),
    )
}

fn sdm_items(m: &SDM) -> Vec<(Obj, Obj)> {
    m.map
        .iter()
        .map(|(i, row)| (number(*i), row_dict(&m.domain, row)))
        .collect()
}

fn rows_obj(m: &Rows, k: &Dom) -> Obj {
    dict(
        m.iter()
            .map(|(i, r)| (number(*i), row_dict(k, r)))
            .collect(),
    )
}

fn swaps_obj(v: &[(usize, usize)]) -> Obj {
    Obj::list(v.iter().map(|s| shape_obj(*s)).collect())
}

fn factors_obj(k: &Dom, v: &[(Vec<El>, i64)]) -> Obj {
    let one = |(f, n): &(Vec<El>, i64)| Obj::tuple(vec![el_list(k, f), Obj::Int(Int::from(*n))]);
    Obj::list(v.iter().map(one).collect())
}

/// `to_str(x, ctx._repr_digits)`.
fn repr_digits(k: &Dom, x: &rsympy_mpf::Mpf) -> String {
    let (Dom::RR(prec) | Dom::CC(prec)) = k else {
        unreachable!("a float of a field of floats")
    };
    rsympy_mpf::to_str(x, rsympy_mpf::repr_dps(*prec), true, None, None, false)
}

/// `str(a)` or `repr(a)` of an element.
fn elem_text(k: &Dom, a: &El, repr: bool) -> String {
    match (repr, a) {
        (_, El::Int(n)) => n.to_string(),
        (true, El::Rat(q)) => format!("MPQ({},{})", q.numer(), q.denom()),
        (true, El::GaussZ(z)) => format!("ZZ_I({}, {})", z.0, z.1),
        (true, El::GaussQ(z)) => format!("QQ_I({}, {})", z.0, z.1),
        (true, El::Ff(v)) => {
            let Dom::FF(f) = k else {
                unreachable!("an element of GF(p)")
            };
            let kind = if f.symmetric { "Symmetric" } else { "" };
            format!("{kind}ModularIntegerMod{}({v})", f.modulus)
        }
        (true, El::Real(x)) => format!("mpf('{}')", repr_digits(k, x)),
        (true, El::Cplx(z)) => {
            let part = |x| repr_digits(k, x);
            format!("mpc(real='{}', imag='{}')", part(&z.0), part(&z.1))
        }
        (_, a) => {
            let str = super::namespace::builtin("str").expect("a builtin");
            match eval::call(&Obj::from_entry(str), vec![elem(k, a.clone())], vec![]) {
                Obj::Str(s) => s.to_string(),
                _ => unreachable!("str() gives a str"),
            }
        }
    }
}

/// `str(obj)` or `repr(obj)`.
fn text(o: &DomObj, repr: bool) -> String {
    let full = |name, k: &Dom, rows: String, (m, n): (usize, usize)| {
        format!("{name}({rows}, ({m}, {n}), {})", domain_name(k))
    };
    let k = o.domain();
    let item = |e: &El| elem_text(k, e, repr);
    match o {
        Matrix(m) => {
            let item = |e: &El| elem_text(k, e, false);
            full("DomainMatrix", k, m.text(&item), m.shape())
        }
        Dense(m) if repr => full("DDM", k, m.text(&item), m.shape()),
        Dense(m) => m.text(&item),
        Sparse(m) if repr => full("SDM", k, m.text(&item), m.shape()),
        Sparse(m) => m.text(&item),
        // (repr(element); str is the same)
        Scalar(_, e) => elem_text(k, e, true),
    }
}

/// `M.to_DM()`'s matrix: `M._rep`.
pub(super) fn of_matrix(m: &Mat) -> Obj {
    dm(m.rep.to_dm())
}

fn to_matrix(m: &DomainMatrix) -> Obj {
    matobj::wrap(Mat::from_rep(MatClass::Dense, crate::matrices::Sdm::new(m)))
}

/// `cls._fromrep(rep)`, for the matrices that `cls` itself makes.
pub(super) fn from_rep(cls: MatClass, rep: &Obj) -> Obj {
    let m = matrix_of(rep);
    let k = m.domain();
    if !(k.is_zz() || *k == Dom::QQ || k.is_exraw())
        || !matches!(m.rep, crate::polys::matrices::Rep::Sparse(_))
    {
        not_ported("_fromrep of a dense matrix, or one over another domain");
    }
    matobj::wrap(Mat::from_rep(cls, crate::matrices::Sdm::new(&m)))
}

/// `DomainMatrix.from_Matrix(M, fmt, **kwargs)`.
fn from_matrix(m: &Mat, dense: bool, opts: &Keywords) -> DomainMatrix {
    m.domain_matrix(dense, &Options::build(&[], opts))
}

// ---------------------------------------------------------------------------
// classes and functions

fn first_is_ours(args: &Args) -> bool {
    matches!(args.pos.first(), Some(Obj::DomMat(_)))
}

/// A method that was taken as an attribute first, as Python code does.
fn call_object(func: &Obj, args: Args) -> Result<Obj, Args> {
    match func {
        Obj::Method(m) if matches!(m.0, Obj::DomMat(_) | Obj::Entry(_)) => method(&m.0, &m.1, args),
        _ => Err(args),
    }
}

fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    if let Some(name) = target.strip_prefix("builtins.") {
        if !first_is_ours(&args) {
            return Err(args);
        }
        return builtin(name, args);
    }
    if let Some(name) = target.strip_prefix("sympy.matrices.normalforms.") {
        args.name = name.to_string();
        return Ok(super::mateig::normal_forms(name, args));
    }
    if let Some(name) = target.strip_prefix("sympy.matrices.determinant._det_") {
        args.name = format!("_det_{name}");
        return super::mateig::determinant(name, args);
    }
    let Some(path) = target.strip_prefix("sympy.polys.matrices.") else {
        return Err(args);
    };
    args.name = path.rsplit('.').next().expect("a name").to_string();
    Ok(match path {
        "domainmatrix.DM" => {
            let [rows, k] = args.bind(["rows", "domain"], 2);
            dm(from_list(&required(rows), &domain(&required(k))))
        }
        "domainmatrix.DomainMatrix" => new_dm(args),
        "ddm.DDM" => {
            let [rows, shape, k] = args.bind(["rowslist", "shape", "domain"], 3);
            dense(new_ddm(
                &required(rows),
                &required(shape),
                &domain(&required(k)),
            ))
        }
        "sdm.SDM" => {
            let [rows, shape, k] = args.bind(["elemsdict", "shape", "domain"], 3);
            let (shape, k) = (size(&required(shape)), domain(&required(k)));
            if let Some(Obj::List(items)) = &rows {
                // `dict(items)`: rows of two entries are taken for items
                let outside = |row: &Obj| {
                    let row = dispatch::iterate(row);
                    let Some(Obj::Int(i)) = row.first().filter(|_| row.len() == 2) else {
                        return false;
                    };
                    usize::try_from(int(&Obj::Int(i.clone()))).is_ok_and(|i| i >= shape.0)
                };
                let items = items.borrow();
                if items.iter().any(outside)
                    && items.iter().all(|r| dispatch::iterate(r).len() == 2)
                {
                    raise(ErrorKind::DMBadInputError, "Row out of range");
                }
                not_ported("a SDM from a list");
            }
            sparse(SDM::new(dod(&required(rows), shape, &k), shape, &k))
        }
        "domainscalar.DomainScalar" => {
            let [e, k] = args.bind(["element", "domain"], 2).map(required);
            let Obj::Domain(k) = &k else {
                type_error("domain should be of type Domain");
            };
            let of_type = match &e {
                Obj::Int(_) => k.is_zz(),
                Obj::Elem(e) => e.0 == *k,
                Obj::Expr(_) => k.is_exraw(),
                _ => false,
            };
            if !of_type {
                type_error(format!(
                    "element {e:?} should be in domain {}",
                    domain_name(k)
                ));
            }
            wrap(Scalar(k.clone(), el(k, &e)))
        }
        _ => return function(path, args),
    })
}

/// `DomainMatrix(rows, shape, domain, fmt=None)`.
fn new_dm(mut args: Args) -> Obj {
    let fmt = args.take("fmt");
    let [rows, shape, k] = args.bind(["rows", "shape", "domain"], 3).map(required);
    if matches!(ours(&rows), Some(Dense(_) | Sparse(_))) {
        type_error("Use from_rep to initialise from SDM/DDM");
    }
    let k = domain(&k);
    let m = match &rows {
        Obj::List(_) => DomainMatrix::dense(new_ddm(&rows, &shape, &k)),
        Obj::Dict(_) => {
            let shape = size(&shape);
            DomainMatrix::sparse(SDM::new(dod(&rows, shape, &k), shape, &k))
        }
        _ => type_error("Input should be list-of-lists or dict-of-dicts"),
    };
    dm(match text_arg(fmt).as_deref() {
        None => m,
        Some("sparse") => m.to_sparse(),
        Some("dense") => m.to_dense(),
        Some(_) => raise(ErrorKind::ValueError, "fmt should be 'sparse' or 'dense'"),
    })
}

/// `DomainMatrix.from_list(rows, domain)`.
fn from_list(rows: &Obj, k: &Dom) -> DomainMatrix {
    let rows: Vec<Vec<Obj>> = dispatch::iterate(rows)
        .iter()
        .map(dispatch::iterate)
        .collect();
    let ncols = rows.first().map_or(0, Vec::len);
    let conv = |o: &Obj| {
        let v = match o {
            Obj::Tuple(t) => super::polyobj::call_domain(k, t),
            o => super::polyobj::call_domain(k, std::slice::from_ref(o)),
        };
        el(k, &v)
    };
    let list: Vec<Vec<El>> = (rows.iter())
        .map(|r| r.iter().map(conv).collect())
        .collect();
    DomainMatrix::new(list, (rows.len(), ncols), k)
}

/// Lists of lists of elements of one domain, as the functions of `dense`
/// take them.
fn plain_rows(o: &Obj, k: Option<&Dom>) -> (Dom, Vec<Vec<El>>) {
    let Some(rows) = row_lists(o) else {
        not_ported(format!("a {} for a list of lists", eval::type_name(o)));
    };
    let k = k.cloned().or_else(|| {
        let first = rows.iter().flatten().next()?;
        match first {
            Obj::Expr(_) => Some(crate::polys::domains::exraw_domain()),
            o => own_domain(o).map(|(k, _)| k),
        }
    });
    let k = k.unwrap_or(Dom::QQ);
    let list = (rows.iter())
        .map(|r| r.iter().map(|o| entry(&k, o)).collect())
        .collect();
    (k, list)
}

/// Puts `rows` into the list `o` in its place.
fn put_rows(o: &Obj, k: &Dom, rows: &[Vec<El>]) {
    match o {
        Obj::List(l) => {
            let new: Vec<Obj> = rows.iter().map(|r| el_list(k, r)).collect();
            *l.borrow_mut() = new;
        }
        Obj::DomMat(m) => match &mut *m.borrow_mut() {
            Dense(m) => m.list = rows.to_vec(),
            _ => unreachable!("a list"),
        },
        _ => unreachable!("a list"),
    }
}

/// A list of rows as a `DDM`.
fn as_ddm(rows: Vec<Vec<El>>, cols: usize, k: &Dom) -> DDM {
    let shape = (rows.len(), cols);
    DDM::new(rows, shape, k)
}

fn width(rows: &[Vec<El>]) -> usize {
    rows.first().map_or(0, Vec::len)
}

fn function(path: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match path {
        "eigen.dom_eigenvects" => {
            let [a, l] = args.bind(["A", "l"], 1);
            let l = given(l).map_or_else(
                || crate::symbol::dummy(Some("lambda"), &[]),
                |o| o.as_expr().expect("a Symbol").clone(),
            );
            let (rational, algebraic) = eigen::dom_eigenvects(&matrix_of(&required(a)), &l);
            let rational = rational.into_iter().map(|(k, v, n, basis)| {
                Obj::tuple(vec![
                    Obj::Domain(k.clone()),
                    elem(&k, v),
                    Obj::Int(Int::from(n)),
                    dm(basis),
                ])
            });
            let algebraic = algebraic.into_iter().map(|(k, minpoly, n, basis)| {
                Obj::tuple(vec![
                    Obj::Domain(k.clone()),
                    Obj::Expr(eigen::minpoly_of(&k, &minpoly).expr()),
                    Obj::Int(Int::from(n)),
                    dm(basis),
                ])
            });
            Obj::tuple(vec![
                Obj::list(rational.collect()),
                Obj::list(algebraic.collect()),
            ])
        }
        "eigen.dom_eigenvects_to_sympy" => {
            let options = std::mem::take(&mut args.kw);
            let [rational, algebraic, class] =
                args.bind(["rational_eigenvects", "algebraic_eigenvects", "Matrix"], 3);
            let quad = |o: &Obj| {
                let v = dispatch::iterate(o);
                <[Obj; 4]>::try_from(v).expect("four items")
            };
            if !options.is_empty() || !dispatch::iterate(&required(algebraic)).is_empty() {
                not_ported("dom_eigenvects_to_sympy of algebraic eigenvalues");
            }
            let class = match required(class) {
                Obj::Entry(e) => matobj::matrix_class(e.target),
                _ => None,
            };
            let class = class.unwrap_or_else(|| not_ported("eigenvectors of another class"));
            let rational: Vec<_> = (dispatch::iterate(&required(rational)).iter())
                .map(|o| {
                    let [k, value, n, basis] = quad(o);
                    let k = domain(&k);
                    let value = el(&k, &value);
                    (k, value, int(&n), matrix_of(&basis))
                })
                .collect();
            let found = eigen::dom_eigenvects_to_sympy(&rational, &[], &Default::default());
            Obj::list(
                found
                    .into_iter()
                    .map(|(value, n, vects)| {
                        let vects = vects.into_iter().map(|v| {
                            let rows = v.len();
                            matobj::wrap(crate::matrices::Mat::new(class, rows, 1, v))
                        });
                        Obj::tuple(vec![
                            Obj::Expr(value),
                            Obj::Int(Int::from(n)),
                            Obj::list(vects.collect()),
                        ])
                    })
                    .collect(),
            )
        }
        "linsolve._linsolve" => {
            let [eqs, syms] = args.bind(["eqs", "syms"], 2).map(|o| {
                let v = dispatch::iterate(&required(o));
                v.iter().map(eval::sympify_expr).collect::<Vec<_>>()
            });
            match linsolve::linsolve(&eqs, &syms) {
                None => Obj::None,
                // (the symbols that are 0 come from a set)
                Some(d)
                    if d.iter()
                        .filter(|(_, v)| **v == crate::numbers::s::zero())
                        .count()
                        > 1 =>
                {
                    not_ported("the order of a set of symbols")
                }
                Some(d) => dict(
                    d.into_iter()
                        .map(|(k, v)| (Obj::Expr(k), Obj::Expr(v)))
                        .collect(),
                ),
            }
        }
        "lll._ddm_lll" => {
            let [x, d, transform] = args.bind(["x", "delta", "return_transform"], 1);
            let x = DomainMatrix::dense(ddm_of(&required(x)));
            let d = delta(d);
            let (y, t) = if transform.is_some_and(|o| o.truthy()) {
                let (y, t) = x.lll_transform(&d);
                (y, dense(t.to_ddm()))
            } else {
                (x.lll(&d), Obj::None)
            };
            Obj::tuple(vec![dense(y.to_ddm()), t])
        }
        "lll.ddm_lll" | "lll.ddm_lll_transform" => {
            let [x, d] = args.bind(["x", "delta"], 1);
            let x = DomainMatrix::dense(ddm_of(&required(x)));
            let d = delta(d);
            if path == "lll.ddm_lll" {
                return Ok(dense(x.lll(&d).to_ddm()));
            }
            let (y, t) = x.lll_transform(&d);
            Obj::tuple(vec![dense(y.to_ddm()), dense(t.to_ddm())])
        }
        "normalforms.smith_normal_form" => {
            let [m] = args.bind(["m"], 1);
            dm(normalforms::smith_normal_form(&matrix_of(&required(m))))
        }
        "normalforms.is_smith_normal_form" => {
            let [m] = args.bind(["m"], 1);
            Obj::Bool(normalforms::is_smith_normal_form(&matrix_of(&required(m))))
        }
        "normalforms.invariant_factors" => {
            let [m] = args.bind(["m"], 1);
            let m = matrix_of(&required(m));
            let v = normalforms::invariant_factors(&m);
            Obj::tuple(v.into_iter().map(|e| elem(m.domain(), e)).collect())
        }
        "normalforms.smith_normal_decomp" => {
            let [m] = args.bind(["m"], 1);
            let (a, s, t) = normalforms::smith_normal_decomp(&matrix_of(&required(m)));
            Obj::tuple(vec![dm(a), dm(s), dm(t)])
        }
        "normalforms.hermite_normal_form" => {
            let (d, check) = (args.take("D"), args.take("check_rank"));
            let [a] = args.bind(["A"], 1);
            let d = given(d).map(|o| match o {
                Obj::Int(n) => n,
                _ => raise(
                    ErrorKind::DMDomainError,
                    "Modulus D must be positive element of domain ZZ.",
                ),
            });
            let check = check.is_some_and(|o| o.truthy());
            let a = matrix_of(&required(a));
            dm(normalforms::hermite_normal_form(&a, d.as_ref(), check))
        }
        "normalforms._hermite_normal_form" => {
            let [a] = args.bind(["A"], 1);
            dm(normalforms::hermite_normal_form(
                &matrix_of(&required(a)),
                None,
                false,
            ))
        }
        "normalforms._hermite_normal_form_modulo_D" => {
            let [a, d] = args.bind(["A", "D"], 2);
            let d = match required(d) {
                Obj::Int(n) => n,
                _ => raise(
                    ErrorKind::DMDomainError,
                    "Modulus D must be positive element of domain ZZ.",
                ),
            };
            let a = matrix_of(&required(a));
            dm(normalforms::hermite_normal_form(&a, Some(&d), false))
        }
        "sdm.sdm_irref" => {
            let [a] = args.bind(["A"], 1);
            let a = required(a);
            let (k, rows) = plain_dod(&a, None);
            let (rows, pivots, nonzero) = sdm::sdm_irref(&rows, &k);
            let nonzero = nonzero.iter().map(|(j, set)| {
                let set = set.iter().map(|i| Obj::Int(i.clone())).collect();
                (number(*j), Obj::Set(Rc::new(set)))
            });
            Obj::tuple(vec![
                rows_obj(&rows, &k),
                numbers(pivots),
                dict(nonzero.collect()),
            ])
        }
        "sdm.sdm_rref_den" => {
            let [a, k] = args.bind(["A", "K"], 2).map(required);
            let (k, rows) = plain_dod(&a, Some(&domain(&k)));
            let (rows, den, pivots) = sdm::sdm_rref_den(&rows, &k);
            Obj::tuple(vec![rows_obj(&rows, &k), elem(&k, den), numbers(pivots)])
        }
        _ => match path.strip_prefix("dense.ddm_") {
            Some(name) => return dense_function(name, args),
            None => return Err(args),
        },
    })
}

/// A dict of dicts of elements of one domain.
fn plain_dod(o: &Obj, k: Option<&Dom>) -> (Dom, Rows) {
    let k = k.cloned().or_else(|| {
        let rows = dict_items(o);
        let (_, first) = rows.first()?;
        let (_, e) = dict_items(first).first()?.clone();
        match &e {
            Obj::Expr(_) => Some(crate::polys::domains::exraw_domain()),
            o => own_domain(o).map(|(k, _)| k),
        }
    });
    let k = k.unwrap_or(Dom::QQ);
    let rows = dod(o, (usize::MAX, usize::MAX), &k);
    (k, rows)
}

/// The functions of `sympy.polys.matrices.dense`.
fn dense_function(name: &str, mut args: Args) -> Result<Obj, Args> {
    /// A function that changes its first argument.
    fn change(a: &Obj, f: impl FnOnce(DDM) -> DDM) -> Obj {
        let (k, rows) = plain_rows(a, None);
        let cols = width(&rows);
        put_rows(a, &k, &f(as_ddm(rows, cols, &k)).list);
        Obj::None
    }
    let other = |o: &Obj| {
        let (k, rows) = plain_rows(o, None);
        let cols = width(&rows);
        as_ddm(rows, cols, &k)
    };
    Ok(match name {
        "transpose" => {
            let [m] = args.bind(["matrix"], 1);
            let m = other(&required(m));
            el_lists(&m.domain, &m.transpose().list)
        }
        "iadd" | "isub" => {
            let [a, b] = args.bind(["a", "b"], 2).map(required);
            let b = other(&b);
            change(&a, |a| if name == "iadd" { a.add(&b) } else { a.sub(&b) })
        }
        "ineg" => {
            let [a] = args.bind(["a"], 1);
            change(&required(a), |a| a.neg())
        }
        "imul" | "irmul" => {
            let [a, b] = args.bind(["a", "b"], 2).map(required);
            change(&a, |a| {
                let b = factor(&a.domain, &b);
                if name == "imul" {
                    a.mul(&b)
                } else {
                    a.rmul(&b)
                }
            })
        }
        "imatmul" => {
            let [a, b, c] = args.bind(["a", "b", "c"], 3).map(required);
            let (b, c) = (other(&b), other(&c));
            change(&a, |a| {
                let product = a.domain.clone();
                let bc = b.matmul(&c);
                if bc.shape() != a.shape() || bc.domain != product {
                    not_ported("ddm_imatmul with other shapes or domains");
                }
                a.add(&bc)
            })
        }
        "irref" => {
            let [a, pivot] = args.bind(["a", "_partial_pivot"], 1);
            let a = required(a);
            let (k, mut rows) = plain_rows(&a, None);
            let partial = pivot.is_some_and(|o| o.truthy());
            let pivots = ddm::irref(&mut rows, partial, &k);
            put_rows(&a, &k, &rows);
            numbers(pivots)
        }
        "irref_den" => {
            let [a, k] = args.bind(["a", "K"], 2).map(required);
            let (k, mut rows) = plain_rows(&a, Some(&domain(&k)));
            let (den, pivots) = ddm::irref_den(&mut rows, &k);
            put_rows(&a, &k, &rows);
            Obj::tuple(vec![elem(&k, den), numbers(pivots)])
        }
        "idet" => {
            let [a, k] = args.bind(["a", "K"], 2).map(required);
            let (k, mut rows) = plain_rows(&a, Some(&domain(&k)));
            let det = ddm::idet(&mut rows, &k);
            put_rows(&a, &k, &rows);
            elem(&k, det)
        }
        "iinv" => {
            let [ainv, a, k] = args.bind(["ainv", "a", "K"], 3).map(required);
            let (k, rows) = plain_rows(&a, Some(&domain(&k)));
            let cols = width(&rows);
            if rows.len() != cols && !rows.is_empty() {
                raise(ErrorKind::DMNonSquareMatrixError, "");
            }
            let inv = as_ddm(rows, cols, &k).inv();
            put_rows(&ainv, &k, &inv.list);
            Obj::None
        }
        "ilu" => {
            let [a] = args.bind(["a"], 1);
            let a = required(a);
            let (k, mut rows) = plain_rows(&a, None);
            let swaps = ddm::ilu(&mut rows, &k);
            put_rows(&a, &k, &rows);
            swaps_obj(&swaps)
        }
        "ilu_split" => {
            let [l, u, k] = args.bind(["L", "U", "K"], 3).map(required);
            let k = domain(&k);
            let (_, mut lower) = plain_rows(&l, Some(&k));
            let (_, mut upper) = plain_rows(&u, Some(&k));
            let swaps = ddm::ilu_split(&mut lower, &mut upper, &k);
            put_rows(&l, &k, &lower);
            put_rows(&u, &k, &upper);
            swaps_obj(&swaps)
        }
        "ilu_solve" => {
            let [x, l, u, swaps, b] = args.bind(["x", "L", "U", "swaps", "b"], 5).map(required);
            let swaps: Vec<_> = dispatch::iterate(&swaps).iter().map(size).collect();
            let (k, lower) = plain_rows(&l, None);
            let (_, upper) = plain_rows(&u, Some(&k));
            let (_, right) = plain_rows(&b, Some(&k));
            let (n, m, o) = (width(&lower), width(&upper), width(&right));
            let solution = ddm::ilu_solve(
                &as_ddm(lower, n, &k),
                &as_ddm(upper, m, &k),
                &swaps,
                &as_ddm(right, o, &k),
            );
            put_rows(&x, &k, &solution.list);
            Obj::None
        }
        "berk" => {
            let [m, k] = args.bind(["M", "K"], 2).map(required);
            let (k, rows) = plain_rows(&m, Some(&domain(&k)));
            let v: Vec<Vec<El>> = (ddm::berk(&rows, &k).into_iter())
                .map(|e| vec![e])
                .collect();
            el_lists(&k, &v)
        }
        _ => return Err(args),
    })
}

/// A builtin function of one of the objects.
fn builtin(name: &str, args: Args) -> Result<Obj, Args> {
    let o = ours(&args.pos[0]).expect("checked by the caller");
    Ok(match (name, args.pos.as_slice()) {
        ("str" | "repr", [_]) => Obj::str(&text(&o, name == "repr")),
        ("bool", [_]) => Obj::Bool(o.truthy()),
        ("type", [_]) => dispatch::object(o.class(), true),
        ("dict", [_]) => match &o {
            Sparse(m) => dict(sdm_items(m)),
            _ => return Err(args),
        },
        ("list", [x]) => Obj::list(dispatch::iterate(x)),
        ("tuple", [x]) => Obj::tuple(dispatch::iterate(x)),
        ("len", [_]) => match &o {
            Dense(m) => number(m.rows),
            Sparse(m) => number(m.map.len()),
            _ => type_error(format!(
                "object of type '{}' has no len()",
                eval::type_name(&args.pos[0])
            )),
        },
        ("hasattr", [_, Obj::Str(name)]) => Obj::Bool(has(&o, name)),
        ("isinstance", [_, class]) => Obj::Bool(isinstance(&o, class)),
        ("divmod", [_, b]) => match (&o, ours(b)) {
            (Scalar(k, x), Some(Scalar(k2, y))) => {
                let (k, x, y) = unify_scalars(k, x, &k2, &y);
                let (q, r) = k.div(&x, &y);
                Obj::tuple(vec![wrap(Scalar(k.clone(), q)), wrap(Scalar(k.clone(), r))])
            }
            (Scalar(..), None) if !matches!(b, Obj::DomMat(_)) => {
                type_error("unsupported operand type(s) for divmod()")
            }
            _ => return Err(args),
        },
        _ => return Err(args),
    })
}

fn isinstance(o: &DomObj, class: &Obj) -> bool {
    match class {
        Obj::Tuple(v) => v.iter().any(|c| isinstance(o, c)),
        Obj::Entry(e) => {
            e.target == o.class()
                || e.target == "builtins.object"
                || matches!(
                    (o, e.target),
                    (Dense(_), "builtins.list") | (Sparse(_), "builtins.dict")
                )
        }
        o => not_ported(format!("isinstance with a {}", eval::type_name(o))),
    }
}

/// The names of each class that do not start with two underscores.
fn has(o: &DomObj, name: &str) -> bool {
    if name.starts_with("__") {
        not_ported(format!("hasattr with {name}"));
    }
    attribute_of(o, name).is_some() || methods(o).contains(&name)
}

fn methods(o: &DomObj) -> &'static [&'static str] {
    match o {
        Matrix(_) => MATRIX_METHODS,
        Dense(_) => DENSE_METHODS,
        Sparse(_) => SPARSE_METHODS,
        Scalar(..) => SCALAR_METHODS,
    }
}

#[rustfmt::skip]
const MATRIX_METHODS: &[&str] = &[
    "_check", "_scalarmul", "_solve", "_unify_domain", "_unify_fmt", "add", "adj_det",
    "adj_poly_det", "adjugate", "applyfunc", "cancel_denom", "cancel_denom_elementwise",
    "charpoly", "charpoly_base", "charpoly_berk", "charpoly_factor_blocks",
    "charpoly_factor_list", "choose_domain", "clear_denoms", "clear_denoms_rowwise",
    "columnspace", "content", "convert_to", "copy", "det", "diag", "diagonal", "eval_poly",
    "eval_poly_mul", "extract", "eye", "fflu", "flat", "from_Matrix", "from_dict_sympy",
    "from_dod", "from_dod_like", "from_dok", "from_flat_nz", "from_list", "from_list_flat",
    "from_list_sympy", "from_rep", "get_domain", "getitem_sympy", "hstack", "inv", "inv_den",
    "iter_items", "iter_values", "lll", "lll_transform", "lu", "lu_solve", "matmul", "mul",
    "mul_elementwise", "neg", "nnz", "nullspace", "nullspace_from_rref", "ones", "pow",
    "primitive", "qr", "rank", "rmul", "rowspace", "rref", "rref_den", "rscalarmul",
    "scalarmul", "scc", "solve_den", "solve_den_charpoly", "solve_den_rref", "sub",
    "to_Matrix", "to_ddm", "to_dense", "to_dfm", "to_dfm_or_ddm", "to_dod", "to_dok",
    "to_field", "to_flat_nz", "to_list", "to_list_flat", "to_sdm", "to_sparse", "to_sympy",
    "transpose", "unify", "unify_eq", "vstack", "zeros",
];

#[rustfmt::skip]
const DENSE_METHODS: &[&str] = &[
    "_check", "_fflu", "add", "append", "applyfunc", "charpoly", "clear", "convert_to", "copy",
    "count", "det", "diag", "diagonal", "extend", "extract", "extract_slice", "eye", "fflu",
    "flat", "flatiter", "from_ddm", "from_dod", "from_dok", "from_flat_nz", "from_list",
    "from_list_flat", "getitem", "hstack", "index", "insert", "inv", "is_diagonal", "is_lower",
    "is_upper", "is_zero_matrix", "iter_items", "iter_values", "lll", "lll_transform", "lu",
    "lu_solve", "matmul", "mul", "mul_elementwise", "neg", "nnz", "nullspace",
    "nullspace_from_rref", "ones", "particular", "pop", "qr", "remove", "reverse", "rmul",
    "rref", "rref_den", "scc", "setitem", "sort", "sub", "to_ddm", "to_dfm", "to_dfm_or_ddm",
    "to_dod", "to_dok", "to_flat_nz", "to_list", "to_list_flat", "to_sdm", "transpose",
    "vstack", "zeros",
];

#[rustfmt::skip]
const SPARSE_METHODS: &[&str] = &[
    "add", "applyfunc", "charpoly", "clear", "convert_to", "copy", "det", "diag", "diagonal",
    "extract", "extract_slice", "eye", "fflu", "from_ddm", "from_dod", "from_dok",
    "from_flat_nz", "from_list", "from_list_flat", "fromkeys", "get", "getitem", "hstack",
    "inv", "is_diagonal", "is_lower", "is_upper", "is_zero_matrix", "items", "iter_items",
    "iter_values", "keys", "lll", "lll_transform", "lu", "lu_solve", "matmul", "mul",
    "mul_elementwise", "neg", "new", "nnz", "nullspace", "nullspace_from_rref", "ones",
    "particular", "pop", "popitem", "qr", "rmul", "rref", "rref_den", "scc", "setdefault",
    "setitem", "sub", "to_ddm", "to_dfm", "to_dfm_or_ddm", "to_dod", "to_dok", "to_flat_nz",
    "to_list", "to_list_flat", "to_sdm", "transpose", "update", "values", "vstack", "zeros",
];

const SCALAR_METHODS: &[&str] = &[
    "convert_to",
    "from_sympy",
    "is_one",
    "is_zero",
    "new",
    "to_domain",
    "to_sympy",
    "unify",
];

// ---------------------------------------------------------------------------
// attributes and methods

fn attribute_of(o: &DomObj, name: &str) -> Option<Obj> {
    let flag = |b| Some(Obj::Bool(b));
    match (o, name) {
        (o, "domain") => Some(Obj::Domain(o.domain().clone())),
        (Matrix(m), _) => match name {
            "rep" => Some(match &m.rep {
                crate::polys::matrices::Rep::Dense(m) => dense(m.clone()),
                crate::polys::matrices::Rep::Sparse(m) => sparse(m.clone()),
            }),
            "shape" => Some(shape_obj(m.shape())),
            "is_zero_matrix" => flag(m.is_zero_matrix()),
            "is_upper" => flag(m.is_upper()),
            "is_lower" => flag(m.is_lower()),
            "is_diagonal" => flag(m.is_diagonal()),
            "is_square" => flag(m.is_square()),
            _ => None,
        },
        (Scalar(k, e), "element") => Some(elem(k, e.clone())),
        (Dense(DDM { rows, cols, .. }) | Sparse(SDM { rows, cols, .. }), _) => match name {
            "shape" => Some(shape_obj((*rows, *cols))),
            "rows" => Some(number(*rows)),
            "cols" => Some(number(*cols)),
            "fmt" => Some(Obj::str(match o {
                Dense(_) => "dense",
                _ => "sparse",
            })),
            "is_DFM" => flag(false),
            "is_DDM" => flag(matches!(o, Dense(_))),
            _ => None,
        },
        _ => None,
    }
}

fn attribute(obj: &Obj, name: &str) -> Option<Obj> {
    if let Obj::Entry(e) = obj
        && e.target == "sympy.matrices.utilities._dotprodsimp_state"
        && name == "state"
    {
        let state = crate::matrices::simp::state();
        return Some(state.map_or(Obj::None, Obj::Bool));
    }
    if let Obj::Entry(e) = obj {
        let class = e.target.strip_prefix("sympy.polys.matrices.")?;
        let known = match class {
            "domainmatrix.DomainMatrix" => MATRIX_METHODS,
            "ddm.DDM" => DENSE_METHODS,
            "sdm.SDM" => SPARSE_METHODS,
            _ => return None,
        };
        return known
            .contains(&name)
            .then(|| Obj::Method(Rc::new((obj.clone(), name.to_string()))));
    }
    let o = ours(obj)?;
    if let Some(v) = attribute_of(&o, name) {
        return Some(v);
    }
    if name.starts_with("__") {
        return None;
    }
    if methods(&o).contains(&name) {
        return Some(Obj::Method(Rc::new((obj.clone(), name.to_string()))));
    }
    raise(
        ErrorKind::AttributeError,
        format!(
            "'{}' object has no attribute '{name}'",
            eval::type_name(obj)
        ),
    )
}

fn method(obj: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    if let Obj::Entry(e) = obj {
        let Some(class) = e.target.strip_prefix("sympy.polys.matrices.") else {
            return Err(args);
        };
        args.name = name.to_string();
        return class_method(class, name, args);
    }
    let Obj::DomMat(cell) = obj else {
        return Err(args);
    };
    args.name = name.to_string();
    let o = cell.borrow().clone();
    if !methods(&o).contains(&name) {
        attribute(obj, name);
        not_ported(format!("calling the attribute {name}"));
    }
    // (`matmul` looks at the domains first)
    let other = args.pos.first().and_then(ours);
    if name == "matmul" && other.as_ref().is_some_and(|b| b.domain() != o.domain()) {
        raise(ErrorKind::DMDomainError, "Domain mismatch");
    }
    if let (Sparse(m), "rref") = (&o, name)
        && let Some(m) = all_rational(m)
    {
        // (which does not ask the domain for anything)
        none(&mut args);
        let (mut r, pivots) = m.rref();
        r.domain = Dom::ZZ;
        return Ok(Obj::tuple(vec![sparse(r), numbers(pivots)]));
    }
    if mixed(&o) || other.as_ref().is_some_and(mixed) {
        computed(obj);
        computed(&args.pos[0]);
    }
    match (&o, name) {
        // these change the object
        (Dense(_) | Sparse(_), "setitem") => {
            let [i, j, value] = args.bind(["i", "j", "value"], 3).map(required);
            let v = el(o.domain(), &value);
            match &mut *cell.borrow_mut() {
                Dense(m) => m.setitem(int(&i), int(&j), v),
                Sparse(m) => m.setitem(int(&i), int(&j), v),
                _ => unreachable!("a DDM or SDM"),
            }
            Ok(Obj::None)
        }
        (Matrix(m), _) => matrix_method(m, name, args),
        (Dense(m), _) => dense_method(m, name, args),
        (Sparse(m), _) => sparse_method(m, name, args),
        (Scalar(k, e), _) => scalar_method(k, e, name, args),
    }
}

/// `fmt` or another name that says dense or sparse.
fn no_dfm() -> ! {
    raise(
        ErrorKind::NotImplementedError,
        "DFM requires GROUND_TYPES=flint.",
    )
}

/// A method that needs an instance, called on the class: Python passes the
/// first argument as the object.
fn unbound(class: &str, name: &str, mut args: Args) -> Result<Obj, Args> {
    match args.pos.first() {
        Some(o @ Obj::DomMat(m)) if m.borrow().class().ends_with(class) => {
            let o = o.clone();
            args.pos.remove(0);
            method(&o, name, args)
        }
        _ => Err(args),
    }
}

fn class_method(class: &str, name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match (class, name) {
        ("domainmatrix.DomainMatrix", _) => match name {
            "from_rep" => {
                let [rep] = args.bind(["rep"], 1);
                match ours(&required(rep)) {
                    Some(Dense(m)) => dm(DomainMatrix::dense(m)),
                    Some(Sparse(m)) => dm(DomainMatrix::sparse(m)),
                    _ => type_error("rep should be of type DDM or SDM"),
                }
            }
            "from_list" => {
                let [rows, k] = args.bind(["rows", "domain"], 2).map(required);
                dm(from_list(&rows, &domain(&k)))
            }
            "from_list_sympy" | "from_dict_sympy" => {
                let kw = std::mem::take(&mut args.kw);
                let [m, n, items] = args.bind(["nrows", "ncols", "rows"], 3).map(required);
                let shape = size(&Obj::tuple(vec![m, n]));
                if name == "from_list_sympy" {
                    let rows: Vec<Vec<Obj>> = (dispatch::iterate(&items).iter())
                        .map(dispatch::iterate)
                        .collect();
                    if rows.len() != shape.0 || rows.iter().any(|r| r.len() != shape.1) {
                        raise(ErrorKind::AssertionError, "");
                    }
                    let flat: Vec<Expr> =
                        (rows.iter().flatten()).map(eval::sympify_strict).collect();
                    let (k, flat) = choose(&flat, &kw);
                    let mut flat = flat.into_iter();
                    let rows = (0..shape.0).map(|_| flat.by_ref().take(shape.1).collect());
                    return Ok(dm(DomainMatrix::new(rows.collect(), shape, &k)));
                }
                let raw: Vec<(i64, Vec<(i64, Obj)>)> = dict_items(&items)
                    .iter()
                    .map(|(i, row)| {
                        let row = dict_items(row);
                        (int(i), row.into_iter().map(|(j, e)| (int(&j), e)).collect())
                    })
                    .collect();
                let inside = |i: i64, n: usize| usize::try_from(i).is_ok_and(|i| i < n);
                if !raw.iter().all(|(i, _)| inside(*i, shape.0)) {
                    raise(ErrorKind::DMBadInputError, "Row out of range");
                }
                if !raw
                    .iter()
                    .flat_map(|r| &r.1)
                    .all(|(j, _)| inside(*j, shape.1))
                {
                    raise(ErrorKind::DMBadInputError, "Column out of range");
                }
                let flat: Vec<Expr> = raw
                    .iter()
                    .flat_map(|r| &r.1)
                    .map(|(_, e)| eval::sympify_strict(e))
                    .collect();
                let (k, flat) = choose(&flat, &kw);
                let mut flat = flat.into_iter();
                let mut map = Rows::new();
                for (i, row) in &raw {
                    let row = row
                        .iter()
                        .map(|(j, _)| (*j as usize, flat.next().expect("one")));
                    map.insert(*i as usize, row.collect());
                }
                dm(DomainMatrix::sparse(SDM::new(map, shape, &k)))
            }
            "from_Matrix" => {
                let mut kw = std::mem::take(&mut args.kw);
                let fmt = match kw.iter().position(|(k, _)| k == "fmt") {
                    Some(i) => Some(kw.remove(i).1),
                    None => args.pos.get(1).cloned(),
                };
                args.pos.truncate(1);
                let [m] = args.bind(["M"], 1);
                let m = required(m);
                let Some(m) = matobj::matrix(&m) else {
                    not_ported(format!("from_Matrix of a {}", eval::type_name(&m)));
                };
                let is_dense = text_arg(fmt).as_deref() == Some("dense");
                dm(from_matrix(&m, is_dense, &kw))
            }
            "get_domain" => {
                let kw = std::mem::take(&mut args.kw);
                let [items] = args.bind(["items_sympy"], 1);
                let items: Vec<Expr> = (dispatch::iterate(&required(items)).iter())
                    .map(eval::sympify_expr)
                    .collect();
                let (k, v) = choose(&items, &kw);
                let v = el_list(&k, &v);
                Obj::tuple(vec![Obj::Domain(k), v])
            }
            "from_list_flat" => {
                let [v, shape, k] = args.bind(["elements", "shape", "domain"], 3).map(required);
                let k = domain(&k);
                dm(DomainMatrix::dense(list_flat(&v, &shape, &k)))
            }
            "from_dod" | "from_dok" => {
                let [d, shape, k] = args.bind(["dod", "shape", "domain"], 3).map(required);
                dm(DomainMatrix::sparse(sdm_from(name, &d, &shape, &k)))
            }
            "eye" | "zeros" | "ones" | "diag" => match shaped(class, name, args)? {
                Dense(m) => dm(DomainMatrix::dense(m)),
                Sparse(m) => dm(DomainMatrix::sparse(m)),
                _ => unreachable!("a DDM or SDM"),
            },
            _ => return unbound("DomainMatrix", name, args),
        },
        ("ddm.DDM", _) => match name {
            "eye" | "zeros" | "ones" | "diag" => wrap(shaped(class, name, args)?),
            "from_ddm" => {
                let [m] = args.bind(["other"], 1);
                dense(ddm_of(&required(m)))
            }
            "from_list" => {
                let [rows, shape, k] = args.bind(["rowslist", "shape", "domain"], 3).map(required);
                dense(new_ddm(&rows, &shape, &domain(&k)))
            }
            "from_list_flat" => {
                let [v, shape, k] = args.bind(["flat", "shape", "domain"], 3).map(required);
                dense(list_flat(&v, &shape, &domain(&k)))
            }
            "from_flat_nz" => {
                let [v, data, k] = args.bind(["elements", "data", "domain"], 3).map(required);
                dense(from_flat_nz(&v, &data, &domain(&k)).to_ddm())
            }
            "from_dod" | "from_dok" => {
                let [d, shape, k] = args.bind(["dod", "shape", "domain"], 3).map(required);
                // (the zeros are written, too; the matrix is the same)
                dense(sdm_from(name, &d, &shape, &k).to_ddm())
            }
            _ => return unbound("DDM", name, args),
        },
        ("dfm.DFM_dummy", "_supports_domain") => {
            let [_] = args.bind(["domain"], 1);
            Obj::Bool(false)
        }
        ("dfm.DFM_dummy", "_get_flint_func") => {
            let [_] = args.bind(["domain"], 1);
            no_dfm()
        }
        ("sdm.SDM", _) => match name {
            "eye" | "zeros" | "ones" | "diag" => wrap(shaped(class, name, args)?),
            "new" => {
                let [d, shape, k] = args.bind(["sdm", "shape", "domain"], 3).map(required);
                let (shape, k) = (size(&shape), domain(&k));
                sparse(SDM::new(dod(&d, shape, &k), shape, &k))
            }
            "from_ddm" => {
                let [m] = args.bind(["ddm"], 1);
                sparse(SDM::from_ddm(&ddm_of(&required(m))))
            }
            "from_list" => {
                let [rows, shape, k] = args.bind(["ddm", "shape", "domain"], 3).map(required);
                sparse(SDM::from_ddm(&new_ddm(&rows, &shape, &domain(&k))))
            }
            "from_list_flat" => {
                let [v, shape, k] = args.bind(["elements", "shape", "domain"], 3).map(required);
                sparse(SDM::from_ddm(&list_flat(&v, &shape, &domain(&k))))
            }
            "from_flat_nz" => {
                let [v, data, k] = args.bind(["elements", "data", "domain"], 3).map(required);
                sparse(from_flat_nz(&v, &data, &domain(&k)))
            }
            "from_dod" | "from_dok" => {
                let [d, shape, k] = args.bind(["dod", "shape", "domain"], 3).map(required);
                sparse(sdm_from(name, &d, &shape, &k))
            }
            _ => return unbound("SDM", name, args),
        },
        ("domainscalar.DomainScalar", "new") => {
            let [e, k] = args.bind(["element", "domain"], 2).map(required);
            let k = domain(&k);
            let e = el(&k, &e);
            wrap(Scalar(k, e))
        }
        ("domainscalar.DomainScalar", "from_sympy") => {
            let [e] = args.bind(["expr"], 1);
            let (k, v) = choose(&[eval::sympify_expr(&required(e))], &vec![]);
            wrap(Scalar(k, v.into_iter().next().expect("one")))
        }
        ("domainscalar.DomainScalar", _) => return unbound("DomainScalar", name, args),
        _ => return Err(args),
    })
}

fn list_flat(v: &Obj, shape: &Obj, k: &Dom) -> DDM {
    if !matches!(v, Obj::List(_)) {
        raise(ErrorKind::AssertionError, "");
    }
    DDM::from_list_flat(&els(k, v), size(shape), k)
}

fn from_flat_nz(v: &Obj, data: &Obj, k: &Dom) -> SDM {
    let (places, shape) = flat_data(data);
    let dok: PyDict<(usize, usize), El> = places.into_iter().zip(els(k, v)).collect();
    let dok: Vec<_> = dok.into_iter().collect();
    SDM::from_dok(dok, shape, k)
}

fn sdm_from(name: &str, d: &Obj, shape: &Obj, k: &Obj) -> SDM {
    let (shape, k) = (size(shape), domain(k));
    if name == "from_dok" {
        SDM::from_dok(dok(d, &k), shape, &k)
    } else {
        SDM::from_dod(&dod(d, shape, &k), shape, &k)
    }
}

/// `eye`, `zeros`, `ones` and `diag` of the three classes. The matrix over a
/// class of `DomainMatrix` has the format SymPy makes there.
fn shaped(class: &str, name: &str, mut args: Args) -> Result<DomObj, Args> {
    let is_ddm = class == "ddm.DDM";
    if class == "domainmatrix.DomainMatrix" && name == "zeros" {
        args.take("fmt");
    }
    if name == "diag" {
        let [v, k, shape] = args.bind(["diagonal", "domain", "shape"], 2);
        let k = domain(&required(k));
        let v = els(&k, &required(v));
        let shape = match given(shape) {
            Some(_) if is_ddm => type_error("diag() takes 3 positional arguments"),
            Some(o) => size(&o),
            None => (v.len(), v.len()),
        };
        let m = SDM::diag(&v, &k, shape);
        return Ok(if is_ddm { Dense(m.to_ddm()) } else { Sparse(m) });
    }
    let [shape, k] = args.bind(["shape", "domain"], 2).map(required);
    let k = domain(&k);
    let shape = if name == "eye" {
        square_or(&shape)
    } else {
        size(&shape)
    };
    Ok(match (name, is_ddm) {
        ("eye", true) => Dense(DDM::eye(shape, &k)),
        ("eye", false) => Sparse(SDM::eye(shape, &k)),
        ("zeros", true) => Dense(DDM::zeros(shape, &k)),
        ("zeros", false) => Sparse(SDM::zeros(shape, &k)),
        (_, false) if class == "sdm.SDM" => {
            let row = |_| (0..shape.1).map(|j| (j, k.one())).collect();
            let map: Rows = (0..shape.0).map(|i| (i, row(i))).collect();
            Sparse(SDM::new(map, shape, &k))
        }
        _ => Dense(DDM::ones(shape, &k)),
    })
}

/// `func` as a function of elements.
fn apply(func: &Obj, k: &Dom, new: &Dom) -> impl FnMut(&El) -> El + use<> {
    let (func, k, new) = (func.clone(), k.clone(), new.clone());
    move |e: &El| el(&new, &eval::call(&func, vec![elem(&k, e.clone())], vec![]))
}

fn none(args: &mut Args) {
    let [] = args.bind([], 0);
}

fn one_dm(args: &mut Args, name: &str) -> DomainMatrix {
    let [b] = args.bind([name], 1);
    matrix_of(&required(b))
}

fn pivots_arg(o: Option<Obj>) -> Option<Vec<usize>> {
    let v = indices(&given(o)?);
    Some(v.into_iter().map(|i| i as usize).collect())
}

fn dms(v: impl IntoIterator<Item = DomainMatrix>) -> Obj {
    Obj::tuple(v.into_iter().map(dm).collect())
}

/// The answers that `DomainMatrix` passes on from its representation.
fn shared(m: &DomainMatrix, name: &str, args: &mut Args) -> Option<Obj> {
    let k = m.domain();
    let at = |(i, j): (usize, usize)| shape_obj((i, j));
    Some(match name {
        "to_list" => {
            none(args);
            el_lists(k, &m.to_list())
        }
        "to_list_flat" => {
            none(args);
            el_list(k, &m.to_list().concat())
        }
        "to_flat_nz" => {
            none(args);
            let (v, (places, shape)) = m.to_flat_nz();
            let places = Obj::tuple(places.into_iter().map(at).collect());
            Obj::tuple(vec![
                el_list(k, &v),
                Obj::tuple(vec![places, shape_obj(shape)]),
            ])
        }
        "to_dod" => {
            none(args);
            rows_obj(&m.to_dod(), k)
        }
        "to_dok" => {
            none(args);
            let items = m.items();
            dict(
                items
                    .into_iter()
                    .map(|(p, e)| (at(p), elem(k, e)))
                    .collect(),
            )
        }
        "iter_values" => {
            none(args);
            let v: Vec<Obj> = m.items().into_iter().map(|(_, e)| elem(k, e)).collect();
            Obj::Iter(Rc::new(super::pyobj::PyIter::new(v.into_iter())))
        }
        "iter_items" => {
            none(args);
            let v: Vec<Obj> = (m.items().into_iter())
                .map(|(p, e)| Obj::tuple(vec![at(p), elem(k, e)]))
                .collect();
            Obj::Iter(Rc::new(super::pyobj::PyIter::new(v.into_iter())))
        }
        "nnz" => {
            none(args);
            number(m.nnz())
        }
        "to_dfm" => no_dfm(),
        "diagonal" => {
            none(args);
            el_list(k, &m.diagonal())
        }
        _ => return None,
    })
}

fn matrix_method(m: &DomainMatrix, name: &str, mut args: Args) -> Result<Obj, Args> {
    let k = m.domain();
    if let Some(v) = shared(m, name, &mut args) {
        return Ok(v);
    }
    let with_den = |(a, d): (DomainMatrix, El)| Obj::tuple(vec![dm(a), elem(k, d)]);
    Ok(match name {
        "copy" => {
            none(&mut args);
            dm(m.clone())
        }
        "getitem_sympy" => {
            let [i, j] = args.bind(["i", "j"], 2).map(required);
            Obj::Expr(to_sympy(k, &m.getitem(int(&i), int(&j))))
        }
        "extract" => {
            let [r, c] = args.bind(["rowslist", "colslist"], 2).map(required);
            dm(m.extract(&indices(&r), &indices(&c)))
        }
        "choose_domain" => {
            let kw = std::mem::take(&mut args.kw);
            none(&mut args);
            let (v, data) = m.to_sympy().to_flat_nz();
            let v: Vec<Expr> = v.iter().map(crate::polys::domains::ex).collect();
            let (dom, v) = choose(&v, &kw);
            dm(m.from_flat_nz(v, &data, &dom))
        }
        "convert_to" => {
            let [k] = args.bind(["K"], 1);
            dm(m.convert_to(&domain(&required(k))))
        }
        "to_sympy" => {
            none(&mut args);
            dm(m.to_sympy())
        }
        "to_field" => {
            none(&mut args);
            dm(m.to_field())
        }
        "to_sparse" => {
            none(&mut args);
            dm(m.to_sparse())
        }
        "to_dense" => {
            none(&mut args);
            dm(m.to_dense())
        }
        "to_ddm" | "to_dfm_or_ddm" => {
            none(&mut args);
            dense(m.to_ddm())
        }
        "to_sdm" => {
            none(&mut args);
            sparse(m.to_sdm())
        }
        "to_Matrix" => {
            none(&mut args);
            to_matrix(m)
        }
        "unify" => {
            let fmt = text_arg(args.take("fmt"));
            args.no_more_keywords();
            let sparse = fmt.map(|f| match f.as_str() {
                "sparse" => true,
                "dense" => false,
                _ => raise(ErrorKind::ValueError, "fmt should be 'sparse' or 'dense'"),
            });
            let mut all = vec![m.clone()];
            all.extend(args.pos.iter().map(matrix_of));
            dms(DomainMatrix::unify_all(all, sparse))
        }
        "from_flat_nz" => {
            let [v, data, k] = args.bind(["elements", "data", "domain"], 3).map(required);
            let k = domain(&k);
            dm(m.from_flat_nz(els(&k, &v), &flat_data(&data), &k))
        }
        "from_dod_like" => {
            let [d, new] = args.bind(["dod", "domain"], 1);
            let new = given(new).map_or_else(|| k.clone(), |o| domain(&o));
            let map = dod(&required(d), m.shape(), &new);
            let s = SDM::from_dod(&map, m.shape(), &new);
            dm(if m.is_sparse() {
                DomainMatrix::sparse(s)
            } else {
                DomainMatrix::dense(s.to_ddm())
            })
        }
        "transpose" => {
            none(&mut args);
            dm(m.transpose())
        }
        "flat" => {
            none(&mut args);
            el_list(k, &m.to_list().concat())
        }
        "rank" => {
            none(&mut args);
            number(m.rank())
        }
        "hstack" | "vstack" => {
            args.no_more_keywords();
            let rest: Vec<DomainMatrix> = args.pos.iter().map(matrix_of).collect();
            dm(if name == "hstack" {
                m.hstack(&rest)
            } else {
                m.vstack(&rest)
            })
        }
        "applyfunc" => {
            let [func, new] = args.bind(["func", "domain"], 1);
            let new = given(new).map_or_else(|| k.clone(), |o| domain(&o));
            dm(m.applyfunc(&mut apply(&required(func), k, &new), &new))
        }
        "add" => dm(m.add(&one_dm(&mut args, "B"))),
        "sub" => dm(m.sub(&one_dm(&mut args, "B"))),
        "matmul" => dm(m.matmul(&one_dm(&mut args, "B"))),
        "mul_elementwise" => dm(m.mul_elementwise(&one_dm(&mut args, "B"))),
        "unify_eq" => Obj::Bool(m.unify_eq(&one_dm(&mut args, "B"))),
        "neg" => {
            none(&mut args);
            dm(m.neg())
        }
        "mul" | "rmul" | "scalarmul" | "rscalarmul" => {
            let [b] = args.bind(["b"], 1);
            let b = factor(k, &required(b));
            dm(match name {
                "mul" => m.mul(&b),
                "rmul" => m.rmul(&b),
                _ => m.scalarmul(&b, name == "rscalarmul"),
            })
        }
        "pow" => {
            let [n] = args.bind(["n"], 1);
            match required(n) {
                Obj::Int(n) => dm(m.pow(&n)),
                o => not_ported(format!("pow with a {}", eval::type_name(&o))),
            }
        }
        "scc" => {
            none(&mut args);
            Obj::list(m.scc().into_iter().map(numbers).collect())
        }
        "clear_denoms" | "clear_denoms_rowwise" => {
            let [convert] = args.bind(["convert"], 0);
            let convert = convert.is_some_and(|o| o.truthy());
            if name == "clear_denoms" {
                let ((d, kd), num) = m.clear_denoms(convert);
                Obj::tuple(vec![wrap(Scalar(kd, d)), dm(num)])
            } else {
                let (d, num) = m.clear_denoms_rowwise(convert);
                dms([d, num])
            }
        }
        "cancel_denom" | "cancel_denom_elementwise" => {
            let [d] = args.bind(["denom"], 1);
            let d = match required(d) {
                Obj::Int(n) if n.is_zero() => {
                    raise(ErrorKind::ZeroDivisionError, "denominator is zero")
                }
                d => el(k, &d),
            };
            if name == "cancel_denom" {
                with_den(m.cancel_denom(&d))
            } else {
                let (a, b) = m.cancel_denom_elementwise(&d);
                dms([a, b])
            }
        }
        "content" => {
            none(&mut args);
            elem(k, m.content())
        }
        "primitive" => {
            none(&mut args);
            let (c, p) = m.primitive();
            Obj::tuple(vec![elem(k, c), dm(p)])
        }
        "rref" => {
            let method = text_arg(args.take("method"));
            none(&mut args);
            let (r, pivots) = m.rref(method.as_deref());
            Obj::tuple(vec![dm(r), tuple_of(pivots)])
        }
        "rref_den" => {
            let method = text_arg(args.take("method"));
            let keep = args.take("keep_domain").is_none_or(|o| o.truthy());
            none(&mut args);
            let (r, den, pivots) = m.rref_den(method.as_deref(), keep);
            let den = elem(r.domain(), den);
            Obj::tuple(vec![dm(r), den, tuple_of(pivots)])
        }
        "columnspace" => {
            none(&mut args);
            dm(m.columnspace())
        }
        "rowspace" => {
            none(&mut args);
            dm(m.rowspace())
        }
        "nullspace" => {
            let [last] = args.bind(["divide_last"], 0);
            dm(m.nullspace(last.is_some_and(|o| o.truthy())))
        }
        "nullspace_from_rref" => {
            let [pivots] = args.bind(["pivots"], 0);
            dm(m.nullspace_from_rref(pivots_arg(pivots).as_deref()))
        }
        "inv" => {
            none(&mut args);
            dm(m.inv())
        }
        "det" => {
            none(&mut args);
            elem(k, m.det())
        }
        "adj_det" => {
            none(&mut args);
            with_den(m.adj_det())
        }
        "adjugate" => {
            none(&mut args);
            dm(m.adj_det().0)
        }
        "inv_den" => {
            let [method] = args.bind(["method"], 0);
            with_den(m.inv_den(text_arg(method).as_deref()))
        }
        "solve_den" => {
            let [b, method] = args.bind(["b", "method"], 1);
            let b = matrix_of(&required(b));
            unified_den(m.solve_den(&b, text_arg(method).as_deref()))
        }
        "solve_den_rref" => {
            let b = one_dm(&mut args, "b");
            unified_den(m.solve_den_rref(&b))
        }
        "solve_den_charpoly" => {
            let [b, cp, check] = args.bind(["b", "cp", "check"], 1);
            let b = matrix_of(&required(b));
            let cp = given(cp).map(|o| els(k, &o));
            let check = check.is_none_or(|o| o.truthy());
            let (x, d) = m.solve_den_charpoly(&b, cp, check);
            Obj::tuple(vec![dm(x), elem(k, d)])
        }
        "adj_poly_det" => {
            let [cp] = args.bind(["cp"], 0);
            let (f, d) = m.adj_poly_det(given(cp).map(|o| els(k, &o)));
            Obj::tuple(vec![el_list(k, &f), elem(k, d)])
        }
        "eval_poly" => {
            let [p] = args.bind(["p"], 1);
            dm(m.eval_poly(&factors(k, &required(p))))
        }
        "eval_poly_mul" => {
            let [p, b] = args.bind(["p", "B"], 2).map(required);
            dm(m.eval_poly_mul(&factors(k, &p), &matrix_of(&b)))
        }
        "lu" => {
            none(&mut args);
            let (l, u, swaps) = m.lu();
            Obj::tuple(vec![dm(l), dm(u), swaps_obj(&swaps)])
        }
        "qr" => {
            none(&mut args);
            let (q, r) = m.qr();
            dms([q, r])
        }
        "lu_solve" => dm(m.lu_solve(&one_dm(&mut args, "rhs"))),
        "fflu" => {
            none(&mut args);
            dms(m.fflu())
        }
        "_solve" => {
            let (p, n) = m.solve(&one_dm(&mut args, "b"));
            dms([p, n])
        }
        "charpoly" | "charpoly_base" | "charpoly_berk" => {
            none(&mut args);
            let v = match name {
                "charpoly" => m.charpoly(),
                "charpoly_base" => m.charpoly_base(),
                _ => m.charpoly_berk(),
            };
            el_list(k, &v)
        }
        "charpoly_factor_list" => {
            none(&mut args);
            factors_obj(k, &m.charpoly_factor_list())
        }
        "charpoly_factor_blocks" => {
            none(&mut args);
            factors_obj(k, &m.charpoly_factor_blocks())
        }
        "lll" => {
            let [d] = args.bind(["delta"], 0);
            dm(m.lll(&delta(d)))
        }
        "lll_transform" => {
            let [d] = args.bind(["delta"], 0);
            let (a, t) = m.lll_transform(&delta(d));
            dms([a, t])
        }
        // the class methods, called on an object
        _ => return class_method("domainmatrix.DomainMatrix", name, args),
    })
}

fn factors(k: &Dom, o: &Obj) -> Vec<El> {
    dispatch::iterate(o).iter().map(|o| factor(k, o)).collect()
}

fn tuple_of(v: Vec<usize>) -> Obj {
    Obj::tuple(v.into_iter().map(number).collect())
}

/// A matrix with a denominator in its domain.
fn unified_den((a, d): (DomainMatrix, El)) -> Obj {
    let d = elem(a.domain(), d);
    Obj::tuple(vec![dm(a), d])
}

fn dense_method(m: &DDM, name: &str, mut args: Args) -> Result<Obj, Args> {
    let k = &m.domain;
    if !matches!(name, "to_flat_nz")
        && let Some(v) = shared(&DomainMatrix::dense(m.clone()), name, &mut args)
    {
        return Ok(v);
    }
    let other = |args: &mut Args| {
        let [b] = args.bind(["b"], 1);
        ddm_of(&required(b))
    };
    let flag = |args: &mut Args, b: bool| {
        none(args);
        Obj::Bool(b)
    };
    Ok(match name {
        "to_flat_nz" => {
            let s = DomainMatrix::sparse(SDM::from_ddm(m));
            shared(&s, name, &mut args).expect("known above")
        }
        "copy" | "to_ddm" | "to_dfm_or_ddm" => {
            none(&mut args);
            dense(m.clone())
        }
        "to_sdm" => {
            none(&mut args);
            sparse(SDM::from_ddm(m))
        }
        "getitem" => {
            let [i, j] = args.bind(["i", "j"], 2).map(required);
            elem(k, m.getitem(int(&i), int(&j)))
        }
        "extract_slice" => {
            let [a, b] = args.bind(["slice1", "slice2"], 2).map(required);
            dense(m.extract_slice(&places(&a, m.rows), &places(&b, m.cols)))
        }
        "extract" => {
            let [r, c] = args.bind(["rows", "cols"], 2).map(required);
            dense(m.extract(&indices(&r), &indices(&c)))
        }
        "flat" => {
            none(&mut args);
            el_list(k, &m.to_list_flat())
        }
        "convert_to" => {
            let [k] = args.bind(["K"], 1);
            dense(m.convert_to(&domain(&required(k))))
        }
        "transpose" => {
            none(&mut args);
            dense(m.transpose())
        }
        "add" => dense(m.add(&other(&mut args))),
        "sub" => dense(m.sub(&other(&mut args))),
        "matmul" => dense(m.matmul(&other(&mut args))),
        "mul_elementwise" => dense(m.mul_elementwise(&other(&mut args))),
        "lu_solve" => dense(m.lu_solve(&other(&mut args))),
        "neg" => {
            none(&mut args);
            dense(m.neg())
        }
        "mul" | "rmul" => {
            let [b] = args.bind(["b"], 1);
            let b = factor(k, &required(b));
            dense(if name == "mul" { m.mul(&b) } else { m.rmul(&b) })
        }
        "hstack" | "vstack" => {
            args.no_more_keywords();
            let rest: Vec<DDM> = args.pos.iter().map(ddm_of).collect();
            let rest: Vec<&DDM> = rest.iter().collect();
            dense(if name == "hstack" {
                m.hstack(&rest)
            } else {
                m.vstack(&rest)
            })
        }
        "applyfunc" => {
            let [func, new] = args.bind(["func", "domain"], 2).map(required);
            let new = domain(&new);
            dense(m.applyfunc(&mut apply(&func, k, &new), &new))
        }
        "scc" => {
            none(&mut args);
            let v = SDM::from_ddm(m).scc();
            Obj::list(v.into_iter().map(numbers).collect())
        }
        "rref" => {
            none(&mut args);
            let (r, pivots) = m.rref();
            Obj::tuple(vec![dense(r), numbers(pivots)])
        }
        "rref_den" => {
            none(&mut args);
            let (r, den, pivots) = m.rref_den();
            Obj::tuple(vec![dense(r), elem(k, den), numbers(pivots)])
        }
        "nullspace" => {
            none(&mut args);
            let (n, free) = m.nullspace();
            Obj::tuple(vec![dense(n), numbers(free)])
        }
        "nullspace_from_rref" => {
            let [pivots] = args.bind(["pivots"], 0);
            let (n, free) = m.nullspace_from_rref(pivots_arg(pivots).as_deref());
            Obj::tuple(vec![dense(n), numbers(free)])
        }
        "particular" => {
            none(&mut args);
            dense(m.particular())
        }
        "det" => {
            none(&mut args);
            elem(k, m.det())
        }
        "inv" => {
            none(&mut args);
            dense(m.inv())
        }
        "lu" => {
            none(&mut args);
            let (l, u, swaps) = m.lu();
            Obj::tuple(vec![dense(l), dense(u), swaps_obj(&swaps)])
        }
        "fflu" => {
            none(&mut args);
            Obj::tuple(m.fflu().into_iter().map(dense).collect())
        }
        "qr" => {
            none(&mut args);
            let (q, r) = m.qr();
            Obj::tuple(vec![dense(q), dense(r)])
        }
        "charpoly" => {
            none(&mut args);
            el_list(k, &m.charpoly())
        }
        "is_zero_matrix" => flag(&mut args, m.is_zero_matrix()),
        "is_upper" => flag(&mut args, m.is_upper()),
        "is_lower" => flag(&mut args, m.is_lower()),
        "is_diagonal" => flag(&mut args, m.is_upper() && m.is_lower()),
        "lll" | "lll_transform" => {
            let [d] = args.bind(["delta"], 0);
            let (a, d) = (DomainMatrix::dense(m.clone()), delta(d));
            if name == "lll" {
                dense(a.lll(&d).to_ddm())
            } else {
                let (a, t) = a.lll_transform(&d);
                Obj::tuple(vec![dense(a.to_ddm()), dense(t.to_ddm())])
            }
        }
        _ => return class_method("ddm.DDM", name, args),
    })
}

fn sparse_method(m: &SDM, name: &str, mut args: Args) -> Result<Obj, Args> {
    let k = &m.domain;
    if let Some(v) = shared(&DomainMatrix::sparse(m.clone()), name, &mut args) {
        return Ok(v);
    }
    let other = |args: &mut Args| {
        let [b] = args.bind(["B"], 1);
        sdm_of(&required(b))
    };
    let flag = |args: &mut Args, b: bool| {
        none(args);
        Obj::Bool(b)
    };
    Ok(match name {
        "copy" | "to_sdm" => {
            none(&mut args);
            sparse(m.clone())
        }
        "to_ddm" | "to_dfm_or_ddm" => {
            none(&mut args);
            dense(m.to_ddm())
        }
        "getitem" => {
            let [i, j] = args.bind(["i", "j"], 2).map(required);
            elem(k, m.getitem(int(&i), int(&j)))
        }
        "extract_slice" => {
            let [a, b] = args.bind(["slice1", "slice2"], 2).map(required);
            sparse(m.extract_slice(&places(&a, m.rows), &places(&b, m.cols)))
        }
        "extract" => {
            let [r, c] = args.bind(["rows", "cols"], 2).map(required);
            sparse(m.extract(&indices(&r), &indices(&c)))
        }
        "convert_to" => {
            let [k] = args.bind(["K"], 1);
            sparse(m.convert_to(&domain(&required(k))))
        }
        "transpose" => {
            none(&mut args);
            sparse(m.transpose())
        }
        "add" => sparse(m.add(&other(&mut args))),
        "sub" => sparse(m.sub(&other(&mut args))),
        "matmul" => sparse(m.matmul(&other(&mut args))),
        "mul_elementwise" => sparse(m.mul_elementwise(&other(&mut args))),
        "lu_solve" => {
            let b = other(&mut args).to_ddm();
            sparse(SDM::from_ddm(&m.to_ddm().lu_solve(&b)))
        }
        "neg" => {
            none(&mut args);
            sparse(m.neg())
        }
        "mul" | "rmul" => {
            let [b] = args.bind(["b"], 1);
            let b = factor(k, &required(b));
            sparse(if name == "mul" { m.mul(&b) } else { m.rmul(&b) })
        }
        "hstack" | "vstack" => {
            args.no_more_keywords();
            let rest: Vec<SDM> = args.pos.iter().map(sdm_of).collect();
            let rest: Vec<&SDM> = rest.iter().collect();
            sparse(if name == "hstack" {
                m.hstack(&rest)
            } else {
                m.vstack(&rest)
            })
        }
        "applyfunc" => {
            let [func, new] = args.bind(["func", "domain"], 2).map(required);
            let new = domain(&new);
            sparse(m.applyfunc(&mut apply(&func, k, &new), &new))
        }
        "scc" => {
            none(&mut args);
            Obj::list(m.scc().into_iter().map(numbers).collect())
        }
        "rref" => {
            none(&mut args);
            let (r, pivots) = m.rref();
            Obj::tuple(vec![sparse(r), numbers(pivots)])
        }
        "rref_den" => {
            none(&mut args);
            let (r, den, pivots) = m.rref_den();
            Obj::tuple(vec![sparse(r), elem(k, den), numbers(pivots)])
        }
        "nullspace" => {
            none(&mut args);
            let (n, free) = m.nullspace();
            Obj::tuple(vec![sparse(n), numbers(free)])
        }
        "nullspace_from_rref" => {
            let [pivots] = args.bind(["pivots"], 0);
            let (n, free) = m.nullspace_from_rref(pivots_arg(pivots).as_deref());
            Obj::tuple(vec![sparse(n), numbers(free)])
        }
        "particular" => {
            none(&mut args);
            sparse(m.particular())
        }
        "det" => {
            none(&mut args);
            elem(k, m.to_ddm().det())
        }
        "inv" => {
            none(&mut args);
            sparse(SDM::from_ddm(&m.to_ddm().inv()))
        }
        "lu" => {
            none(&mut args);
            let (l, u, swaps) = m.to_ddm().lu();
            Obj::tuple(vec![
                sparse(SDM::from_ddm(&l)),
                sparse(SDM::from_ddm(&u)),
                swaps_obj(&swaps),
            ])
        }
        "fflu" => {
            none(&mut args);
            let v = m.to_ddm().fflu();
            Obj::tuple(v.iter().map(|m| sparse(SDM::from_ddm(m))).collect())
        }
        "qr" => {
            none(&mut args);
            let (q, r) = m.to_ddm().qr();
            Obj::tuple(vec![sparse(SDM::from_ddm(&q)), sparse(SDM::from_ddm(&r))])
        }
        "charpoly" => {
            none(&mut args);
            el_list(k, &m.charpoly())
        }
        "is_zero_matrix" => flag(&mut args, m.map.is_empty()),
        "is_upper" => flag(&mut args, m.is_upper()),
        "is_lower" => flag(&mut args, m.is_lower()),
        "is_diagonal" => flag(&mut args, m.is_diagonal()),
        "lll" | "lll_transform" => {
            let [d] = args.bind(["delta"], 0);
            let (a, d) = (DomainMatrix::sparse(m.clone()), delta(d));
            if name == "lll" {
                sparse(a.lll(&d).to_sdm())
            } else {
                let (a, t) = a.lll_transform(&d);
                Obj::tuple(vec![sparse(a.to_sdm()), sparse(t.to_sdm())])
            }
        }
        // a dict's own
        "keys" => {
            none(&mut args);
            numbers(m.map.keys().copied())
        }
        "values" => {
            none(&mut args);
            Obj::list(sdm_items(m).into_iter().map(|(_, r)| r).collect())
        }
        "items" => {
            none(&mut args);
            let pairs = sdm_items(m).into_iter();
            Obj::list(pairs.map(|(i, r)| Obj::tuple(vec![i, r])).collect())
        }
        "get" => {
            let [i, default] = args.bind(["key", "default"], 1);
            let row = usize::try_from(int(&required(i))).ok();
            match row.and_then(|i| m.map.get(&i)) {
                Some(row) => row_dict(k, row),
                None => default.unwrap_or(Obj::None),
            }
        }
        _ => return class_method("sdm.SDM", name, args),
    })
}

fn unify_scalars(k1: &Dom, a: &El, k2: &Dom, b: &El) -> (Dom, El, El) {
    let k = k1.unify(k2);
    let (a, b) = (k.convert_from(a, k1), k.convert_from(b, k2));
    (k, a, b)
}

fn scalar_method(k: &Dom, e: &El, name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "to_sympy" => {
            none(&mut args);
            Obj::Expr(to_sympy(k, e))
        }
        "to_domain" | "convert_to" => {
            let [new] = args.bind(["domain"], 1);
            let new = domain(&required(new));
            let e = new.convert_from(e, k);
            wrap(Scalar(new, e))
        }
        "unify" => {
            let [other] = args.bind(["other"], 1);
            match ours(&required(other)) {
                Some(Scalar(k2, b)) => {
                    let (k, a, b) = unify_scalars(k, e, &k2, &b);
                    Obj::tuple(vec![wrap(Scalar(k.clone(), a)), wrap(Scalar(k, b))])
                }
                _ => not_ported("DomainScalar.unify with another object"),
            }
        }
        "is_zero" => {
            none(&mut args);
            Obj::Bool(*e == k.zero())
        }
        "is_one" => {
            none(&mut args);
            Obj::Bool(*e == k.one())
        }
        _ => return class_method("domainscalar.DomainScalar", name, args),
    })
}

// ---------------------------------------------------------------------------
// operators

fn unsupported(sign: &str, a: &Obj, b: &Obj) -> ! {
    type_error(format!(
        "unsupported operand type(s) for {sign}: '{}' and '{}'",
        eval::type_name(a),
        eval::type_name(b)
    ))
}

/// `b in K` and the factor that `b` is, for `K` a matrix's domain; `None` if
/// it is not.
fn scalar_in(k: &Dom, b: &Obj) -> Option<El> {
    match b {
        Obj::Int(_) => return Some(factor(k, b)),
        Obj::Expr(_) if k.is_exraw() => return Some(el(k, b)),
        Obj::Elem(e) if e.0 == *k => return Some(e.1.clone()),
        Obj::DomMat(_) | Obj::Matrix(_) | Obj::List(_) | Obj::Dict(_) | Obj::None => return None,
        _ => {}
    }
    match catch_any(&[ErrorKind::CoercionFailed], || convert(k, b)) {
        // (Python multiplies by b as it is)
        Ok(_) => not_ported(format!(
            "a {} times a matrix over {}",
            eval::type_name(b),
            domain_name(k)
        )),
        Err(_) => None,
    }
}

fn binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    let (x, y) = (computed(a), computed(b));
    if x.is_none() && y.is_none() {
        return None;
    }
    let sign = match op {
        Kind::Add => "+",
        Kind::Sub => "-",
        Kind::Mult => "*",
        Kind::MatMult => "@",
        Kind::Div => "/",
        Kind::Mod => "%",
        Kind::Pow => "** or pow()",
        Kind::FloorDiv => "//",
        Kind::BitOr if matches!(x, Some(Sparse(_))) || matches!(y, Some(Sparse(_))) => {
            not_ported("| of an SDM")
        }
        _ => "this operator",
    };
    // a matrix or a scalar on the left
    if let Some(v) = x.as_ref().and_then(|x| forward(op, x, b)) {
        return Some(v);
    }
    if op == Kind::Mult && matches!(a, Obj::Elem(e) if e.0.is_ex()) {
        // `Expression.__mul__` sympifies the matrix
        type_error("'method' object is not iterable");
    }
    // `__rmul__`
    if op == Kind::Mult
        && let Some(y) = &y
    {
        match y {
            Matrix(m) => {
                if let Some(e) = scalar_in(m.domain(), a) {
                    return Some(dm(m.scalarmul(&e, true)));
                }
                if let Some(Scalar(k, e)) = &x {
                    return Some(dm(with_scalar(m, k, e, true)));
                }
            }
            Dense(m) => {
                if let Some(e) = scalar_in(&m.domain, a) {
                    return Some(dense(m.mul(&e)));
                }
            }
            Sparse(m) => {
                if let Some(e) = scalar_in(&m.domain, a) {
                    return Some(sparse(m.rmul(&e)));
                }
            }
            Scalar(..) => {}
        }
    }
    unsupported(sign, a, b)
}

/// `A.unify(B)` of a matrix and a `DomainScalar`, and their product.
fn with_scalar(m: &DomainMatrix, k: &Dom, e: &El, reverse: bool) -> DomainMatrix {
    let new = m.domain().unify(k);
    let e = new.convert_from(e, k);
    m.convert_to(&new).scalarmul(&e, reverse)
}

/// `a.__op__(b)`; `None` for `NotImplemented`.
fn forward(op: Kind, a: &DomObj, b: &Obj) -> Option<Obj> {
    let other = ours(b);
    match (a, &other) {
        (Matrix(m), Some(Matrix(n))) => Some(dm(match op {
            Kind::Add => m.plus(n),
            Kind::Sub => m.minus(n),
            Kind::Mult => m.times(n),
            _ => return None,
        })),
        (Matrix(m), _) => match op {
            Kind::Mult => {
                if let Some(e) = scalar_in(m.domain(), b) {
                    return Some(dm(m.scalarmul(&e, false)));
                }
                match &other {
                    Some(Scalar(k, e)) => Some(dm(with_scalar(m, k, e, false))),
                    _ => None,
                }
            }
            Kind::Div => {
                let k = m.domain();
                Some(dm(match (&other, b) {
                    (Some(Scalar(k, e)), _) => m.div(e, k),
                    (_, Obj::Int(n)) => m.div(&El::Int(n.clone()), &Dom::ZZ),
                    (None, b) if k.is_field() => {
                        let e = catch_any(&[ErrorKind::CoercionFailed], || convert(k, b)).ok()?;
                        m.div(&e, k)
                    }
                    _ => return None,
                }))
            }
            Kind::Pow => match b {
                Obj::Int(n) => Some(dm(m.pow(n))),
                _ => None,
            },
            _ => None,
        },
        (Dense(m), Some(Dense(n))) => Some(dense(match op {
            Kind::Add => m.add(n),
            Kind::Sub => m.sub(n),
            Kind::MatMult => m.matmul(n),
            _ => return None,
        })),
        (Sparse(m), Some(Sparse(n))) => {
            let check = |sign: &str| {
                if m.shape() != n.shape() {
                    let msg = format!("{:?} {sign} {:?}", m.shape(), n.shape());
                    raise(
                        ErrorKind::DMShapeError,
                        format!("Matrix size mismatch: {msg}"),
                    );
                }
            };
            Some(sparse(match op {
                Kind::Add => {
                    check("+");
                    m.add(n)
                }
                Kind::Sub => {
                    check("-");
                    m.sub(n)
                }
                Kind::Mult => m.matmul(n),
                _ => return None,
            }))
        }
        (Dense(m), _) if op == Kind::Mult => scalar_in(&m.domain, b).map(|e| dense(m.mul(&e))),
        (Sparse(m), _) if op == Kind::Mult => scalar_in(&m.domain, b).map(|e| sparse(m.mul(&e))),
        (Scalar(k, x), _) => {
            if op == Kind::Pow {
                return match b {
                    Obj::Int(n) => {
                        let n = n.as_i64().unwrap_or_else(|| not_ported("a large power"));
                        Some(wrap(Scalar(k.clone(), k.pow(x, n))))
                    }
                    _ => None,
                };
            }
            let (k2, y) = match (&other, b) {
                (Some(Scalar(k2, y)), _) => (k2.clone(), y.clone()),
                (_, Obj::Int(n)) if op == Kind::Mult => (Dom::ZZ, El::Int(n.clone())),
                _ => return None,
            };
            let f = match op {
                Kind::Add => Dom::add,
                Kind::Sub => Dom::sub,
                Kind::Mult => Dom::mul,
                Kind::FloorDiv => Dom::quo,
                Kind::Mod => Dom::rem,
                _ => return None,
            };
            let (k, x, y) = unify_scalars(k, x, &k2, &y);
            let v = f(&k, &x, &y);
            Some(wrap(Scalar(k, v)))
        }
        _ => None,
    }
}

fn unary(op: Kind, a: &Obj) -> Option<Obj> {
    let x = computed(a)?;
    Some(match (op, &x) {
        (Kind::USub, Matrix(m)) => dm(m.neg()),
        (Kind::USub, Dense(m)) => dense(m.neg()),
        (Kind::USub, Sparse(m)) => sparse(m.neg()),
        (Kind::USub, Scalar(k, e)) => wrap(Scalar(k.clone(), k.neg(e))),
        (Kind::UAdd, Scalar(..)) => a.clone(),
        (Kind::UAdd | Kind::Invert, _) => type_error(format!(
            "bad operand type for a unary operator: '{}'",
            eval::type_name(a)
        )),
        _ => return None,
    })
}

fn eq(a: &Obj, b: &Obj) -> Option<bool> {
    let dict_eq = |m: &SDM, o: &Obj| {
        let mine = dict(sdm_items(m));
        eval::py_eq(&mine, o)
    };
    Some(match (ours(a), ours(b)) {
        (None, None) => return None,
        (Some(Matrix(x)), Some(Matrix(y))) => x == y,
        (Some(Dense(x)), Some(Dense(y))) => x == y,
        // (a dict's: neither the shape nor the domain counts)
        (Some(Sparse(x)), Some(Sparse(y))) => {
            if x.domain == y.domain {
                x == y
            } else {
                dict_eq(&x, &dict(sdm_items(&y)))
            }
        }
        (Some(Scalar(k1, x)), Some(Scalar(k2, y))) => k1 == k2 && x == y,
        (Some(Sparse(x)), None) => dict_eq(&x, b),
        (None, Some(Sparse(y))) => dict_eq(&y, a),
        _ => false,
    })
}

fn subscript(obj: &Obj, index: &Obj) -> Option<Obj> {
    Some(match ours(obj)? {
        Matrix(m) => {
            let (i, j) = pair(index);
            let k = m.domain().clone();
            let (rows, cols) = m.shape();
            if !matches!(i, Obj::Slice(_)) && !matches!(j, Obj::Slice(_)) {
                return Some(wrap(Scalar(k, m.getitem(int(&i), int(&j)))));
            }
            let part = |o: &Obj, n: usize, what: &str| match o {
                Obj::Slice(_) => places(o, n),
                o => {
                    let i = int(o);
                    let n = n as i64;
                    if !(-n <= i && i < n) {
                        raise(ErrorKind::IndexError, format!("{what} index out of range"));
                    }
                    vec![i.rem_euclid(n) as usize]
                }
            };
            let ri = part(&i, rows, "Row");
            dm(m.extract_slice(&ri, &part(&j, cols, "Column")))
        }
        Dense(m) => match index {
            Obj::Slice(_) => {
                let rows: Vec<Vec<El>> = (places(index, m.rows).into_iter())
                    .map(|i| m.list[i].clone())
                    .collect();
                el_lists(&m.domain, &rows)
            }
            o => {
                let (i, n) = (int(o), m.rows as i64);
                if !(-n <= i && i < n) {
                    raise(ErrorKind::IndexError, "list index out of range");
                }
                el_list(&m.domain, &m.list[i.rem_euclid(n) as usize])
            }
        },
        Sparse(m) => {
            let i = int(index);
            match usize::try_from(i).ok().and_then(|i| m.map.get(&i)) {
                Some(row) => row_dict(&m.domain, row),
                None => raise(ErrorKind::KeyError, i.to_string()),
            }
        }
        Scalar(..) => type_error("'DomainScalar' object is not subscriptable"),
    })
}

/// `obj[index] = value`; whether `obj` is one of ours.
pub(super) fn set_subscript(obj: &Obj, index: &Obj, value: &Obj) -> bool {
    let Obj::DomMat(cell) = obj else {
        return false;
    };
    match &mut *cell.borrow_mut() {
        Matrix(m) => {
            let (i, j) = pair(index);
            let k = m.domain().clone();
            let of_type = match value {
                Obj::Int(_) => k.is_zz(),
                Obj::Elem(e) => e.0 == k,
                Obj::Expr(_) => k.is_exraw(),
                _ => false,
            };
            if !of_type {
                type_error("");
            }
            let (Obj::Int(_), Obj::Int(_)) = (&i, &j) else {
                raise(ErrorKind::NotImplementedError, "");
            };
            m.setitem(int(&i), int(&j), el(&k, value));
        }
        _ => not_ported("item assignment to a DDM or SDM"),
    }
    true
}

fn contains(obj: &Obj, item: &Obj) -> Option<bool> {
    match ours(obj)? {
        Sparse(m) => {
            let i = int(item);
            Some(usize::try_from(i).is_ok_and(|i| m.map.contains_key(&i)))
        }
        _ => not_ported("`in` a matrix over a domain"),
    }
}

fn iterate(obj: &Obj) -> Option<Vec<Obj>> {
    Some(match ours(obj)? {
        Dense(m) => m.list.iter().map(|r| el_list(&m.domain, r)).collect(),
        Sparse(m) => m.map.keys().map(|i| number(*i)).collect(),
        Matrix(_) => type_error("cannot unpack non-iterable int object"),
        Scalar(..) => type_error("'DomainScalar' object is not iterable"),
    })
}
