//! `sympy.polys.matrices` for the evaluator: the classes `DomainMatrix`,
//! `DDM`, `SDM` and `DomainScalar`, and the functions of the package.

use rsympy_num::InOrder;
use std::cell::RefCell;
use std::rc::Rc;

use rsympy_num::{Int, Rational};
use rsympy_poly::{Dom, El};

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::matrices::{Mat, MatClass, sdm as storage};
use crate::polys::constructor::construct_domain;
use crate::polys::domains::{elem_text, ex, ex_el, exraw_domain, to_sympy};
use crate::polys::matrices::ddm::{self, Ddm, Rows};
use crate::polys::matrices::sdm::{self, Map, Row, Sdm};
use crate::polys::matrices::{
    DomainMatrix, Factors, Fmt, Rep, Shape, eigen, elements_differ, lll, normalforms, tolerated,
};
use crate::polys::options::Options;
use crate::polys::poly::Poly;
use crate::testing::{matrix_text, scalar_text};

use super::areas::Area;
use super::ast::Kind;
use super::dispatch;
use super::eval::{self, Args, index, sympify_expr, sympify_strict, type_error, type_name};
use super::ext::PyObject;
use super::instance::Instance;
use super::polyobj::{self, elem, own_domain};
use super::pyobj::Obj;
use super::routes::{flag, given};
use super::routes_domains::items;

const PACKAGE: &str = "sympy.polys.matrices.";
pub const DOMAIN_MATRIX: &str = "sympy.polys.matrices.domainmatrix.DomainMatrix";
pub const DDM: &str = "sympy.polys.matrices.ddm.DDM";
pub const SDM: &str = "sympy.polys.matrices.sdm.SDM";
pub const DOMAIN_SCALAR: &str = "sympy.polys.matrices.domainscalar.DomainScalar";

/// Which class a matrix object has: a `DDM` or `SDM` is the `rep` of a
/// `DomainMatrix`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Wrapper {
    DomainMatrix,
    Raw,
}

/// A `DomainMatrix`, a `DDM` or an `SDM`.
pub struct MatrixObj {
    pub wrapper: Wrapper,
    /// (which a `DomainMatrix` shares with its `rep`)
    pub m: Rc<RefCell<DomainMatrix>>,
}

/// A `DomainScalar`.
pub struct Scalar {
    pub element: El,
    pub domain: Dom,
}

// ---------------------------------------------------------------------------
// objects

pub fn wrap(m: DomainMatrix) -> Obj {
    make(Wrapper::DomainMatrix, m)
}

fn make(wrapper: Wrapper, m: DomainMatrix) -> Obj {
    Obj::Py(Rc::new(MatrixObj {
        wrapper,
        m: Rc::new(RefCell::new(m)),
    }))
}

/// The same matrix as `m` in another wrapper: both see a change.
fn share(wrapper: Wrapper, m: &MatrixObj) -> Obj {
    Obj::Py(Rc::new(MatrixObj {
        wrapper,
        m: m.m.clone(),
    }))
}

/// The `DDM` or `SDM`.
pub fn wrap_rep(m: DomainMatrix) -> Obj {
    make(Wrapper::Raw, m)
}

pub fn wrap_scalar(element: El, domain: &Dom) -> Obj {
    Obj::Py(Rc::new(Scalar {
        element,
        domain: domain.clone(),
    }))
}

pub fn as_matrix(o: &Obj) -> Option<&MatrixObj> {
    match o {
        Obj::Py(p) => p.as_any().downcast_ref(),
        _ => None,
    }
}

/// Whether `o[i]` is a row of `o`, which Python can change: a DDM or SDM.
pub(super) fn gives_rows(o: &Obj) -> bool {
    as_matrix(o).is_some_and(MatrixObj::raw)
}

pub fn as_scalar(o: &Obj) -> Option<&Scalar> {
    match o {
        Obj::Py(p) => p.as_any().downcast_ref(),
        _ => None,
    }
}

/// Whether an object is of one of the classes of this file.
pub fn is_ours(o: &Obj) -> bool {
    as_matrix(o).is_some() || as_scalar(o).is_some()
}

pub fn is_class(path: &str) -> bool {
    matches!(path, DOMAIN_MATRIX | DDM | SDM | DOMAIN_SCALAR)
}

/// The object that `New_(n, class, base, attributes)` stands for.
pub fn from_instance(i: &Instance) -> Obj {
    let domain = || domain_of(&i.get("domain"));
    match i.path() {
        DOMAIN_MATRIX => class_from_rep(&i.get("rep")),
        DOMAIN_SCALAR => wrap_scalar(element(&domain(), &i.get("element")), &domain()),
        DDM => wrap_rep(new_dense(&i.base(), &i.get("shape"), &domain())),
        _ => wrap_rep(new_sparse(&i.base(), &i.get("shape"), &domain())),
    }
}

/// The `DomainMatrix`, if it is one.
pub fn domain_matrix(o: &Obj) -> Option<DomainMatrix> {
    let m = as_matrix(o).filter(|m| m.wrapper == Wrapper::DomainMatrix)?;
    Some(m.get())
}

fn need(o: Option<Obj>) -> DomainMatrix {
    let o = o.expect("required");
    domain_matrix(&o)
        .unwrap_or_else(|| not_ported(format!("a {} for a DomainMatrix", type_name(&o))))
}

fn int(n: usize) -> Obj {
    Obj::Int(Int::from(n as i64))
}

fn shape_obj(s: Shape) -> Obj {
    Obj::tuple(vec![int(s.0), int(s.1)])
}

fn ints(v: &[usize]) -> Vec<Obj> {
    v.iter().map(|i| int(*i)).collect()
}

fn pairs(v: &[(usize, usize)]) -> Vec<Obj> {
    v.iter().map(|p| shape_obj(*p)).collect()
}

fn dict(v: Vec<(Obj, Obj)>) -> Obj {
    Obj::Dict(Rc::new(RefCell::new(v.into())))
}

/// An element of a matrix over `k`, which may be a number of ZZ or QQ in a
/// matrix over the other.
fn item(k: &Dom, e: &El) -> Obj {
    match (k, e) {
        (Dom::QQ, El::Int(n)) => Obj::Int(n.clone()),
        (Dom::ZZ, El::Rat(_)) => elem(&Dom::QQ, e.clone()),
        _ => elem(k, e.clone()),
    }
}

fn row_obj(k: &Dom, v: &[El]) -> Obj {
    Obj::list(v.iter().map(|e| item(k, e)).collect())
}

fn rows_obj(k: &Dom, v: &[Vec<El>]) -> Obj {
    Obj::list(v.iter().map(|r| row_obj(k, r)).collect())
}

fn map_obj(k: &Dom, m: &Map) -> Obj {
    let row = |r: &Row| dict(r.iter().map(|(j, e)| (int(*j), item(k, e))).collect());
    dict(m.iter().map(|(i, r)| (int(*i), row(r))).collect())
}

/// An `int` argument.
fn small(o: &Obj) -> i64 {
    index(o)
        .unwrap_or_else(|| type_error("an integer is required"))
        .as_i64()
        .unwrap_or_else(|| not_ported("a large index"))
}

fn size(o: &Obj) -> usize {
    usize::try_from(small(o)).unwrap_or_else(|_| not_ported("a negative shape"))
}

fn shape_of(o: &Obj) -> Shape {
    match items(o).as_deref() {
        Some([m, n]) => (size(m), size(n)),
        _ => type_error("a shape must be a pair"),
    }
}

/// A shape, or the size of a square.
fn shape_or_size(o: &Obj) -> Shape {
    match index(o) {
        Some(_) => (size(o), size(o)),
        None => shape_of(o),
    }
}

fn domain_of(o: &Obj) -> Dom {
    match o {
        Obj::Domain(k) => k.clone(),
        o => not_ported(format!("a matrix over a {}", type_name(o))),
    }
}

/// An element that the domain has as it is.
fn element(k: &Dom, o: &Obj) -> El {
    if let Some(e) = super::anp::in_field(k, o) {
        return e;
    }
    match (own_domain(o), o) {
        (Some((k0, e)), _) if k0 == *k => e,
        (None, Obj::Expr(e)) if k.is_exraw() => ex_el(e),
        (Some((_, e)), _) if tolerated(&e, k) => e,
        // (an element of a ring that is equal but not the same)
        _ => not_ported("a matrix with elements of another domain"),
    }
}

/// `b` as a factor for the elements of `k`: an `int` works as well as the
/// element it stands for.
fn factor(k: &Dom, o: &Obj) -> El {
    match o {
        Obj::Int(n) => k.from_int(n),
        o => element(k, o),
    }
}

fn list_items(o: &Obj) -> Option<Vec<Obj>> {
    match o {
        Obj::List(l) => Some(l.borrow().clone()),
        _ => None,
    }
}

fn elements(k: &Dom, o: &Obj) -> Vec<El> {
    let v = items(o).unwrap_or_else(|| type_error("expected a list"));
    v.iter().map(|e| element(k, e)).collect()
}

/// `[[...], ...]`, or `None` for another object.
fn read_rows(k: &Dom, o: &Obj) -> Option<Rows> {
    let rows = list_items(o)?;
    rows.iter()
        .map(|r| Some(list_items(r)?.iter().map(|e| element(k, e)).collect()))
        .collect()
}

/// `rows[i][j] = element` for each place, in lists of this shape.
fn check_assigned(places: impl Iterator<Item = (usize, usize)>, (rows, cols): Shape) {
    let mut places = places;
    if places.any(|(i, j)| i >= rows || j >= cols) {
        raise(ErrorKind::IndexError, "list assignment index out of range");
    }
}

/// `{i: {j: element}}`.
fn read_map(k: &Dom, o: &Obj) -> Map {
    let entries = |o: &Obj| match o {
        Obj::Dict(d) => d.borrow().clone(),
        Obj::Py(p) => match p.as_any().downcast_ref::<super::ext::DefaultDict>() {
            Some(d) => d.0.borrow().clone(),
            None => type_error("expected a dict"),
        },
        // (what `dict` takes)
        Obj::Iter(_) => {
            let pairs = super::dispatch::iterate(o);
            let d = pairs
                .iter()
                .map(|p| match &super::dispatch::iterate(p)[..] {
                    [k, v] => (k.clone(), v.clone()),
                    _ => type_error("expected a dict"),
                });
            d.collect::<Vec<_>>().into()
        }
        _ => type_error("expected a dict"),
    };
    let place = |o: &Obj, what: &str| {
        usize::try_from(small(o)).unwrap_or_else(|_| {
            raise(ErrorKind::DMBadInputError, format!("{what} out of range"));
        })
    };
    let row = |o: &Obj| -> Row {
        let items = entries(o);
        let items = items.iter();
        items
            .map(|(j, e)| (place(j, "Column"), element(k, e)))
            .collect()
    };
    let rows = entries(o);
    rows.iter()
        .map(|(i, r)| (place(i, "Row"), row(r)))
        .collect()
}

/// `{(i, j): element}`.
fn read_dok(k: &Dom, o: &Obj) -> Vec<((usize, usize), El)> {
    let Obj::Dict(d) = o else {
        type_error("expected a dict")
    };
    let d = d.borrow();
    d.iter()
        .map(|(p, e)| (shape_of(p), element(k, e)))
        .collect()
}

/// `((places), shape)`, the `data` of `to_flat_nz`.
fn read_data(o: &Obj) -> (Vec<(usize, usize)>, Shape) {
    match items(o).as_deref() {
        Some([places, shape]) => {
            let places = items(places).unwrap_or_default();
            (places.iter().map(shape_of).collect(), shape_of(shape))
        }
        _ => type_error("expected the data of to_flat_nz"),
    }
}

fn index_list(o: &Obj) -> Vec<i64> {
    dispatch::iterate(o).iter().map(small).collect()
}

fn delta_of(o: Option<Obj>) -> Rational {
    match given(o) {
        None => Rational::new(Int::from(3), Int::from(4)).expect("a fraction"),
        Some(o) => match own_domain(&o) {
            Some((Dom::QQ, El::Rat(q))) => q,
            Some((Dom::ZZ, El::Int(n))) => Rational::from_int(n),
            _ => not_ported("LLL with a delta of this type"),
        },
    }
}

fn fmt_of(o: Option<Obj>) -> Option<Fmt> {
    match given(o)? {
        Obj::Str(s) if &*s == "sparse" => Some(Fmt::Sparse),
        Obj::Str(s) if &*s == "dense" => Some(Fmt::Dense),
        _ => raise(ErrorKind::ValueError, "fmt should be 'sparse' or 'dense'"),
    }
}

/// The options that go on to `construct_domain`.
fn options(args: &mut Args) -> Options {
    Options::build(&[], &std::mem::take(&mut args.kw))
}

fn string(o: Option<Obj>) -> Option<String> {
    match given(o)? {
        Obj::Str(s) => Some(s.to_string()),
        _ => type_error("expected a str"),
    }
}

fn factors_obj(k: &Dom, v: Factors) -> Obj {
    let factor = |(f, n): (Vec<El>, i64)| Obj::tuple(vec![row_obj(k, &f), Obj::Int(n.into())]);
    Obj::list(v.into_iter().map(factor).collect())
}

fn places_obj(v: &[(usize, usize)], shape: Shape) -> Obj {
    Obj::tuple(vec![Obj::tuple(pairs(v)), shape_obj(shape)])
}

/// Whether SymPy's matrices store elements of this domain.
pub(super) fn is_plain(m: &DomainMatrix) -> bool {
    let k = m.domain();
    k.is_zz() || k.is_qq() || k.is_exraw()
}

/// `cls._fromrep(rep)`, for a matrix over ZZ, QQ or EXRAW.
pub(crate) fn from_rep(cls: MatClass, m: &DomainMatrix) -> Mat {
    if !is_plain(m) {
        not_ported("a Matrix that stores elements of another domain");
    }
    Mat::from_rep(cls, storage::Sdm::new(m))
}

/// `M.to_DM(domain, **options)`.
pub(crate) fn to_dm(m: &Mat, domain: Option<&Dom>, opt: Option<&Options>) -> DomainMatrix {
    if let Some(k) = domain {
        if opt.is_some() {
            type_error("Options cannot be used with domain parameter");
        }
        return m.rep.to_dm().convert_to(k);
    }
    m.to_dm(opt)
}

/// `M.to_DM(domain, **options)`, from the evaluator.
pub(super) fn to_dm_call(m: &Mat, domain: Option<Obj>, mut args: Args) -> Obj {
    let opt = (!args.kw.is_empty()).then(|| options(&mut args));
    let domain = domain.map(|d| domain_of(&d));
    wrap(to_dm(m, domain.as_ref(), opt.as_ref()))
}

/// `M.choose_domain(**opts)`.
fn choose_domain(m: &DomainMatrix, opt: &Options) -> DomainMatrix {
    let (elements, places) = m.to_sympy().to_flat_nz();
    let elements: Vec<Expr> = elements.iter().map(ex).collect();
    let (k, elements) = construct_domain(&elements, opt);
    m.from_flat_nz(elements, &places, &k)
}

// ---------------------------------------------------------------------------
// the matrices

fn impure() -> ! {
    not_ported("computing with a matrix that holds elements of another domain")
}

/// The methods that only move elements, which may be of another domain.
const MOVES: &[&str] = &[
    "qr",
    "to_ddm",
    "to_dfm",
    "to_dfm_or_ddm",
    "to_dod",
    "to_dok",
    "to_flat_nz",
    "to_list",
    "to_list_flat",
    "to_sdm",
];

/// Methods of `DDM`, `SDM` or `Matrix` that `DomainMatrix` does not have.
const ONLY_RAW: &[&str] = &["extract_slice", "getitem", "particular", "setitem", "trace"];

/// The methods that work the same with the `int`s in a matrix over QQ.
const WITHOUT_DIVISION: &[&str] = &[
    "add",
    "charpoly",
    "convert_to",
    "copy",
    "det",
    "diagonal",
    "extract",
    "extract_slice",
    "flat",
    "getitem",
    "hstack",
    "iter_items",
    "iter_values",
    "matmul",
    "mul",
    "mul_elementwise",
    "neg",
    "nnz",
    "rmul",
    "sub",
    "to_dense",
    "to_field",
    "to_sparse",
    "transpose",
    "vstack",
];

impl MatrixObj {
    fn moves(&self, name: &str) -> bool {
        MOVES.contains(&name) || !self.raw() && matches!(name, "to_dense" | "to_sparse")
    }

    pub(super) fn get(&self) -> DomainMatrix {
        let m = self.m.borrow().clone();
        if !m.is_pure() {
            impure();
        }
        m
    }

    /// The matrix for an operation that never divides, so that the `int`s
    /// which a matrix over QQ may hold make no floats.
    fn loose(&self) -> DomainMatrix {
        let m = self.m.borrow().clone();
        if !m.is_pure() && !m.domain().is_qq() {
            impure();
        }
        m
    }

    /// The matrix for the method `name`.
    fn get_for(&self, name: &str) -> DomainMatrix {
        if self.moves(name) {
            self.m.borrow().clone()
        } else if WITHOUT_DIVISION.contains(&name) {
            self.loose()
        } else {
            self.get()
        }
    }

    fn raw(&self) -> bool {
        self.wrapper == Wrapper::Raw
    }

    fn wrap(&self, m: DomainMatrix) -> Obj {
        make(self.wrapper, m)
    }

    /// An argument of this very class.
    fn same_class(&self, o: &Obj) -> Option<DomainMatrix> {
        let m = as_matrix(o).filter(|m| m.wrapper == self.wrapper)?;
        (!self.raw() || m.m.borrow().fmt() == self.m.borrow().fmt()).then(|| m.loose())
    }

    /// The argument of a method that divides.
    fn pure_operand(&self, o: Option<Obj>) -> DomainMatrix {
        let m = self.operand(o);
        if !m.is_pure() {
            impure();
        }
        m
    }

    fn operand(&self, o: Option<Obj>) -> DomainMatrix {
        self.same_class(&o.expect("required"))
            .unwrap_or_else(|| not_ported("a matrix method with a matrix of another class"))
    }

    fn raw_attribute(&self, name: &str) -> Option<Obj> {
        let m = self.m.borrow();
        let (rows, cols) = m.shape();
        Some(match name {
            "rows" => int(rows),
            "cols" => int(cols),
            "fmt" => Obj::str(match m.fmt() {
                Fmt::Dense => "dense",
                Fmt::Sparse => "sparse",
            }),
            "is_DFM" => Obj::Bool(false),
            "is_DDM" => Obj::Bool(m.fmt() == Fmt::Dense),
            _ => return None,
        })
    }

    fn check_place(&self, i: i64, j: i64) -> (usize, usize) {
        let (m, n) = self.m.borrow().shape();
        let at = crate::polys::matrices::place(i, m).zip(crate::polys::matrices::place(j, n));
        at.unwrap_or_else(|| raise(ErrorKind::IndexError, "index out of range"))
    }

    /// `is_upper()` and the like of a `DDM` or `SDM`; for a `DomainMatrix`
    /// they are attributes.
    fn question(&self, name: &str) -> Option<Obj> {
        let m = self.m.borrow();
        Some(Obj::Bool(match name {
            "is_zero_matrix" => m.is_zero_matrix(),
            "is_upper" => m.is_upper(),
            "is_lower" => m.is_lower(),
            "is_diagonal" => m.is_diagonal(),
            _ => return None,
        }))
    }

    /// `+`, `-`, `*` and `@` of two `DDM`s or `SDM`s, and `add`, `sub`,
    /// `matmul` (`checked`: as the operators do).
    fn raw_op(a: &DomainMatrix, name: &str, b: &DomainMatrix, checked: bool) -> DomainMatrix {
        match (&a.rep, &b.rep) {
            (Rep::Dense(a), Rep::Dense(b)) => match name {
                "add" => a.add(b),
                "sub" => a.sub(b),
                _ => a.matmul(b),
            }
            .into(),
            (Rep::Sparse(a), Rep::Sparse(b)) => match name {
                "add" => {
                    if checked {
                        a.check_same_shape("+", b);
                    }
                    a.add(b)
                }
                "sub" => {
                    if checked {
                        a.check_same_shape("-", b);
                    }
                    a.sub(b)
                }
                _ => a.matmul(b),
            }
            .into(),
            _ => unreachable!("of one class"),
        }
    }

    /// The methods that only `DomainMatrix` has.
    fn own_method(&self, name: &str, mut args: Args) -> Result<Obj, Args> {
        let m = self.get_for(name);
        let k = m.domain().clone();
        let mats = |args: &mut Args| -> Vec<DomainMatrix> {
            std::mem::take(&mut args.pos)
                .into_iter()
                .map(|o| need(Some(o)))
                .collect()
        };
        let tuple = |v: Vec<DomainMatrix>| Obj::tuple(v.into_iter().map(wrap).collect());
        let with_den = |k: &Dom, (x, d): (DomainMatrix, El)| Obj::tuple(vec![wrap(x), elem(k, d)]);
        Ok(match name {
            "to_dense" => wrap(m.to_dense()),
            "to_sparse" => wrap(m.to_sparse()),
            "to_field" => wrap(m.to_field()),
            "to_sympy" => wrap(m.to_sympy()),
            "to_Matrix" => super::matobj::wrap(Mat::of_dm(&m)),
            "getitem_sympy" => {
                let [i, j] = args.bind(["i", "j"], 2);
                let (i, j) = (small(&i.expect("required")), small(&j.expect("required")));
                let (i, j) = self.check_place(i, j);
                Obj::Expr(to_sympy(&k, &m.get(i, j)))
            }
            "choose_domain" => {
                let opt = options(&mut args);
                wrap(choose_domain(&m, &opt))
            }
            "unify" => {
                let fmt = fmt_of(args.take("fmt"));
                let others = mats(&mut args);
                let mut all = vec![&m];
                all.extend(&others);
                let all = DomainMatrix::unify_all(&all, fmt);
                tuple(all.into_iter().map(|m| m.into_owned()).collect())
            }
            "unify_eq" => {
                let [b] = args.bind(["B"], 1);
                Obj::Bool(m.unify_eq(&need(b)))
            }
            "from_rep" => {
                let [rep] = args.bind(["rep"], 1);
                class_from_rep(&rep.expect("required"))
            }
            "from_dod_like" => {
                let [dod, domain] = args.bind(["dod", "domain"], 1);
                let k = given(domain).map_or(k, |d| domain_of(&d));
                let map = read_map(&k, &dod.expect("required"));
                let out = Sdm::from_dok(Sdm::new(map, m.shape(), &k).items(), m.shape(), &k);
                wrap(DomainMatrix::from(out).to_fmt(m.fmt()))
            }
            "flat" => row_obj(&k, &m.to_ddm().to_list_flat()),
            "scalarmul" | "rscalarmul" => {
                let [b] = args.bind(["lamda"], 1);
                let b = factor(&k, &b.expect("required"));
                wrap(if name == "scalarmul" {
                    m.scalarmul(&b)
                } else {
                    m.rscalarmul(&b)
                })
            }
            "pow" => {
                let [n] = args.bind(["n"], 1);
                wrap(m.pow(small(&n.expect("required"))))
            }
            "clear_denoms" => {
                let [convert] = args.bind(["convert"], 0);
                let ((den, ring), num) = m.clear_denoms(flag(convert, false));
                Obj::tuple(vec![wrap_scalar(den, &ring), wrap(num)])
            }
            "clear_denoms_rowwise" => {
                let [convert] = args.bind(["convert"], 0);
                let (mut den, num) = m.clear_denoms_rowwise(flag(convert, false));
                let filled = m.to_sdm().map;
                if filled.len() < m.shape().0 && *den.domain() != k {
                    // SymPy puts the 1 of the field in the matrix over the ring
                    let Rep::Sparse(d) = &mut den.rep else {
                        unreachable!("a diagonal matrix")
                    };
                    if !k.is_qq() {
                        not_ported("clear_denoms_rowwise of a matrix with a zero row");
                    }
                    for i in (0..m.shape().0).filter(|i| !filled.contains_key(i)) {
                        d.set(i, i, k.one());
                    }
                }
                tuple(vec![den, num])
            }
            "cancel_denom" => {
                let [d] = args.bind(["denom"], 1);
                with_den(&k, m.cancel_denom(&factor(&k, &d.expect("required"))))
            }
            "cancel_denom_elementwise" => {
                let [d] = args.bind(["denom"], 1);
                let (n, d) = m.cancel_denom_elementwise(&factor(&k, &d.expect("required")));
                tuple(vec![n, d])
            }
            "content" => elem(&k, m.content()),
            "primitive" => {
                let (c, p) = m.primitive();
                Obj::tuple(vec![elem(&k, c), wrap(p)])
            }
            "rref" => {
                let method = string(args.take("method")).unwrap_or_else(|| "auto".into());
                args.no_more_keywords();
                let (r, pivots) = m.rref_with(&method);
                Obj::tuple(vec![wrap(r), Obj::tuple(ints(&pivots))])
            }
            "rref_den" => {
                let method = string(args.take("method")).unwrap_or_else(|| "auto".into());
                let keep = flag(args.take("keep_domain"), true);
                args.no_more_keywords();
                let (r, den, pivots) = m.rref_den_with(&method, keep);
                let den = den_obj(&r, &k, den);
                Obj::tuple(vec![wrap(r), den, Obj::tuple(ints(&pivots))])
            }
            "rank" => int(m.rank()),
            "columnspace" => wrap(m.columnspace()),
            "rowspace" => wrap(m.rowspace()),
            "nullspace" => {
                let [divide] = args.bind(["divide_last"], 0);
                wrap(m.nullspace(flag(divide, false)))
            }
            "nullspace_from_rref" => {
                let [pivots] = args.bind(["pivots"], 0);
                let pivots = given(pivots).map(|p| places(&p));
                wrap(m.nullspace_from_rref(pivots.as_deref()))
            }
            "adj_det" => with_den(&k, m.adj_det()),
            "adjugate" => wrap(m.adj_det().0),
            "inv_den" => {
                let [method] = args.bind(["method"], 0);
                with_den(&k, m.inv_den(string(method).as_deref()))
            }
            "solve_den" => {
                let [b, method] = args.bind(["b", "method"], 1);
                let b = need(b);
                with_den(
                    &k.unify(b.domain()),
                    m.solve_den(&b, string(method).as_deref()),
                )
            }
            "solve_den_rref" => {
                let [b] = args.bind(["b"], 1);
                let b = need(b);
                with_den(&k.unify(b.domain()), m.solve_den_rref(&b))
            }
            "solve_den_charpoly" => {
                let [b, cp, check] = args.bind(["b", "cp", "check"], 1);
                let cp = given(cp).map(|p| elements(&k, &p));
                let r = m.solve_den_charpoly(&need(b), cp.as_deref(), flag(check, true));
                with_den(&k, r)
            }
            "adj_poly_det" => {
                let [cp] = args.bind(["cp"], 0);
                let cp = given(cp).map(|p| elements(&k, &p));
                let (f, det) = m.adj_poly_det(cp.as_deref());
                Obj::tuple(vec![row_obj(&k, &f), elem(&k, det)])
            }
            "eval_poly" => {
                let [p] = args.bind(["p"], 1);
                wrap(m.eval_poly(&factors_of(&k, &p.expect("required"))))
            }
            "eval_poly_mul" => {
                let [p, b] = args.bind(["p", "B"], 2);
                wrap(m.eval_poly_mul(&factors_of(&k, &p.expect("required")), &need(b)))
            }
            "_solve" => {
                let [b] = args.bind(["b"], 1);
                let (p, n) = m.solve(&need(b));
                tuple(vec![p, n])
            }
            "charpoly" => row_obj(&k, &m.charpoly()),
            "charpoly_base" => row_obj(&k, &m.charpoly_base()),
            "charpoly_berk" => row_obj(&k, &m.charpoly_berk()),
            "charpoly_factor_list" => factors_obj(&k, m.charpoly_factor_list()),
            "charpoly_factor_blocks" => factors_obj(&k, m.charpoly_factor_blocks()),
            "eye" | "zeros" | "ones" | "diag" | "from_list" | "from_list_sympy"
            | "from_dict_sympy" | "from_Matrix" | "from_list_flat" | "from_dod" | "from_dok"
            | "get_domain" => return class_method(DOMAIN_MATRIX, name, args),
            _ => return Err(args),
        })
    }

    /// The methods that only `DDM` and `SDM` have, or have in another way.
    fn raw_method(&self, name: &str, mut args: Args) -> Result<Obj, Args> {
        if let ("matmul", [b]) = (name, args.pos.as_slice())
            && as_matrix(b).is_some_and(|b| b.m.borrow().domain() != self.m.borrow().domain())
        {
            raise(ErrorKind::DMDomainError, "Domain mismatch");
        }
        if name == "rref"
            && let Some((r, pivots)) = rref_of_fractions(&self.m.borrow())
        {
            return Ok(Obj::tuple(vec![wrap_rep(r), Obj::list(ints(&pivots))]));
        }
        let m = self.get_for(name);
        let k = m.domain().clone();
        let with = |m: DomainMatrix, v: &[usize]| Obj::tuple(vec![wrap_rep(m), Obj::list(ints(v))]);
        if args.pos.is_empty()
            && let Some(v) = self.question(name)
        {
            return Ok(v);
        }
        Ok(match name {
            "setitem" => {
                let [i, j, v] = args.bind(["i", "j", "value"], 3);
                let (i, j) = (small(&i.expect("required")), small(&j.expect("required")));
                self.set(i, j, &v.expect("required"));
                Obj::None
            }
            "rref" => match &m.rep {
                Rep::Dense(m) => {
                    let (r, p) = m.rref();
                    with(r.into(), &p)
                }
                Rep::Sparse(m) => {
                    let (r, p) = m.rref();
                    with(r.into(), &p)
                }
            },
            "rref_den" => {
                let (r, den, p): (DomainMatrix, _, _) = match &m.rep {
                    Rep::Dense(m) => {
                        let (r, den, p) = m.rref_den();
                        (r.into(), den, p)
                    }
                    Rep::Sparse(m) => {
                        let (r, den, p) = m.rref_den();
                        (r.into(), den, p)
                    }
                };
                Obj::tuple(vec![wrap_rep(r), elem(&k, den), Obj::list(ints(&p))])
            }
            "nullspace" => match &m.rep {
                Rep::Dense(m) => {
                    let (r, p) = m.nullspace();
                    with(r.into(), &p)
                }
                Rep::Sparse(m) => {
                    let (r, p) = m.nullspace();
                    with(r.into(), &p)
                }
            },
            "nullspace_from_rref" => {
                let [pivots] = args.bind(["pivots"], 0);
                let pivots = given(pivots).map(|p| places(&p));
                match &m.rep {
                    Rep::Dense(m) => {
                        let (r, p) = m.nullspace_from_rref(pivots.as_deref());
                        with(r.into(), &p)
                    }
                    Rep::Sparse(m) => {
                        let (r, p) = m.nullspace_from_rref(pivots.as_deref());
                        with(r.into(), &p)
                    }
                }
            }
            "particular" => wrap_rep(match &m.rep {
                Rep::Dense(m) => m.to_sdm().particular().to_ddm().into(),
                Rep::Sparse(m) => m.particular().into(),
            }),
            "charpoly" => row_obj(&k, &m.charpoly_berk()),
            "inv" => wrap_rep(match &m.rep {
                Rep::Dense(m) => m.inv().into(),
                Rep::Sparse(m) => m.to_ddm().inv().to_sdm().into(),
            }),
            "lu_solve" => {
                let [b] = args.bind(["b"], 1);
                let b = self.pure_operand(b);
                let x: DomainMatrix = m.to_ddm().lu_solve(&b.to_ddm()).into();
                wrap_rep(x.to_fmt(m.fmt()))
            }
            "lu" => {
                let (l, u, swaps) = m.to_ddm().lu();
                let of = |x: Ddm| wrap_rep(DomainMatrix::from(x).to_fmt(m.fmt()));
                Obj::tuple(vec![of(l), of(u), Obj::list(pairs(&swaps))])
            }
            "det" => elem(
                &k,
                match &m.rep {
                    Rep::Dense(m) => m.det(),
                    Rep::Sparse(m) => m.to_ddm().det(),
                },
            ),
            "scc" => {
                let sdm = m.to_sdm();
                Obj::list(sdm.scc().iter().map(|c| Obj::list(ints(c))).collect())
            }
            "add" | "sub" | "matmul" => {
                let [b] = args.bind(["b"], 1);
                wrap_rep(MatrixObj::raw_op(&m, name, &self.operand(b), false))
            }
            "items" | "keys" | "values" if m.fmt() == Fmt::Sparse => {
                let Obj::Dict(d) = map_obj(&k, &m.to_sdm().map) else {
                    unreachable!("a dict")
                };
                let d = d.borrow();
                let of = |(i, r): &(Obj, Obj)| match name {
                    "keys" => i.clone(),
                    "values" => r.clone(),
                    _ => Obj::tuple(vec![i.clone(), r.clone()]),
                };
                Obj::list(d.iter().map(of).collect())
            }
            "flat" => row_obj(&k, &m.to_ddm().to_list_flat()),
            "mul_elementwise" if m.fmt() == Fmt::Sparse => {
                let [b] = args.bind(["B"], 1);
                let b = self.operand(b);
                if *b.domain() != k {
                    raise(ErrorKind::DMDomainError, "");
                }
                wrap_rep(m.mul_elementwise(&b))
            }
            "new" | "from_list" | "from_ddm" | "from_list_flat" | "from_flat_nz" | "from_dod"
            | "from_dok" | "zeros" | "ones" | "eye" | "diag" => {
                return class_method(self.class(), name, args);
            }
            _ => return Err(args),
        })
    }

    /// The methods that all three classes have.
    fn shared_method(&self, name: &str, mut args: Args) -> Obj {
        if let ("__eq__" | "__ne__", [b]) = (name, args.pos.as_slice())
            && as_matrix(b).is_some_and(|b| b.wrapper == self.wrapper)
            && !self.raw()
        {
            return Obj::Bool(PyObject::eq(self, b) == (name == "__eq__"));
        }
        let m = self.get_for(name);
        let k = m.domain().clone();
        let m_raw = self.raw();
        let all = |v: Vec<DomainMatrix>| v.into_iter().map(|m| self.wrap(m)).collect::<Vec<_>>();
        match name {
            "copy" => self.wrap(m),
            "to_ddm" | "to_dfm_or_ddm" => wrap_rep(m.to_dense()),
            "to_dfm" => raise(
                ErrorKind::NotImplementedError,
                "DFM requires GROUND_TYPES=flint.",
            ),
            "applyfunc" => {
                let [f, domain] = args.bind(["func", "domain"], if m_raw { 2 } else { 1 });
                let f = f.expect("required");
                let out = given(domain).map_or(k.clone(), |d| domain_of(&d));
                let apply = |e: &El| {
                    let v = eval::call(&f, vec![elem(&k, e.clone())], vec![]);
                    element(&out, &v)
                };
                let shape = m.shape();
                self.wrap(match m.fmt() {
                    Fmt::Dense => {
                        let rows = m.to_list();
                        let row = |r: &Vec<El>| r.iter().map(apply).collect();
                        Ddm::new(rows.iter().map(row).collect(), shape, &out).into()
                    }
                    Fmt::Sparse => {
                        let row = |(i, r): (&usize, &Row)| {
                            (*i, r.iter().map(|(j, e)| (*j, apply(e))).collect())
                        };
                        Sdm::new(m.to_sdm().map.iter().map(row).collect(), shape, &out).into()
                    }
                })
            }
            "to_sdm" => wrap_rep(m.to_sparse()),
            "to_list" => rows_obj(&k, &m.to_list()),
            "to_list_flat" => row_obj(&k, &m.to_ddm().to_list_flat()),
            "to_flat_nz" => {
                let (elements, places) = m.to_flat_nz();
                Obj::tuple(vec![row_obj(&k, &elements), places_obj(&places, m.shape())])
            }
            "to_dod" => map_obj(&k, &m.to_sdm().map),
            "to_dok" => {
                let items = m.to_sdm().items().into_iter();
                dict(items.map(|(p, e)| (shape_obj(p), elem(&k, e))).collect())
            }
            "iter_values" => row_obj(&k, &m.to_flat_nz().0),
            "iter_items" => {
                let items = m.to_sdm().items().into_iter();
                let item = |(p, e)| Obj::tuple(vec![shape_obj(p), elem(&k, e)]);
                Obj::list(items.map(item).collect())
            }
            "from_flat_nz" => {
                let [e, data, domain] = args.bind(["elements", "data", "domain"], 3);
                let k = domain_of(&domain.expect("required"));
                let (places, shape) = read_data(&data.expect("required"));
                let dok = places.into_iter().zip(elements(&k, &e.expect("required")));
                self.wrap(DomainMatrix::from_dok(dok, shape, &k).to_fmt(m.fmt()))
            }
            "convert_to" => {
                let [k] = args.bind(["K"], 1);
                self.wrap(m.convert_to(&domain_of(&k.expect("required"))))
            }
            "getitem" => {
                let [i, j] = args.bind(["i", "j"], 2);
                let (i, j) = (small(&i.expect("required")), small(&j.expect("required")));
                let (i, j) = self.check_place(i, j);
                elem(&k, m.get(i, j))
            }
            "extract" => {
                let [r, c] = args.bind(["rows", "cols"], 2);
                let (r, c) = (r.expect("required"), c.expect("required"));
                self.wrap(m.extract(&index_list(&r), &index_list(&c)))
            }
            "extract_slice" => {
                let [r, c] = args.bind(["slice1", "slice2"], 2);
                let (r, c) = (r.expect("required"), c.expect("required"));
                let (Obj::Slice(r), Obj::Slice(c)) = (&r, &c) else {
                    type_error("expected slices")
                };
                self.wrap(slices(&m, r, c))
            }
            "transpose" => self.wrap(m.transpose()),
            "nnz" => int(m.nnz()),
            "scc" => Obj::list(m.scc().iter().map(|c| Obj::list(ints(c))).collect()),
            "diagonal" => row_obj(&k, &m.diagonal()),
            "neg" => self.wrap(m.neg()),
            "add" => {
                let [b] = args.bind(["B"], 1);
                self.wrap(m.add(&self.operand(b)))
            }
            "sub" => {
                let [b] = args.bind(["B"], 1);
                self.wrap(m.sub(&self.operand(b)))
            }
            "matmul" => {
                let [b] = args.bind(["B"], 1);
                self.wrap(m.matmul(&self.operand(b)))
            }
            "mul" | "rmul" => {
                let [b] = args.bind(["b"], 1);
                let b = factor(&k, &b.expect("required"));
                self.wrap(if name == "mul" { m.mul(&b) } else { m.rmul(&b) })
            }
            "mul_elementwise" => {
                let [b] = args.bind(["B"], 1);
                self.wrap(m.mul_elementwise(&self.operand(b)))
            }
            "hstack" | "vstack" => {
                let others: Vec<DomainMatrix> = args
                    .pos
                    .into_iter()
                    .map(|o| self.operand(Some(o)))
                    .collect();
                let others: Vec<&DomainMatrix> = others.iter().collect();
                if self.raw() && others.iter().any(|b| *b.domain() != k) {
                    raise(ErrorKind::AssertionError, "");
                }
                self.wrap(if name == "hstack" {
                    m.hstack(&others)
                } else {
                    m.vstack(&others)
                })
            }
            "det" => elem(&k, m.det()),
            "inv" => self.wrap(m.inv()),
            "lu" => {
                let (l, u, swaps) = m.lu();
                let mut v = all(vec![l, u]);
                v.push(Obj::list(pairs(&swaps)));
                Obj::tuple(v)
            }
            "qr" => {
                // (it divides by elements of the domain only)
                let (q, r) = converted(m).qr();
                Obj::tuple(all(vec![q, r]))
            }
            "fflu" => Obj::tuple(all(m.fflu().into())),
            "lu_solve" => {
                let [b] = args.bind(["rhs"], 1);
                self.wrap(m.lu_solve(&self.pure_operand(b)))
            }
            "lll" => {
                let [delta] = args.bind(["delta"], 0);
                self.wrap(m.lll(&delta_of(delta)))
            }
            "lll_transform" => {
                let [delta] = args.bind(["delta"], 0);
                let (y, t) = m.lll_transform(&delta_of(delta));
                Obj::tuple(all(vec![y, t]))
            }
            _ => not_ported(format!("{}.{name}", self.name())),
        }
    }

    fn name(&self) -> &'static str {
        self.class().rsplit('.').next().expect("a name")
    }

    /// `rep.setitem(i, j, value)`.
    fn set(&self, i: i64, j: i64, value: &Obj) {
        let (i, j) = self.check_place(i, j);
        let mut m = self.m.borrow_mut();
        let e = element(m.domain(), value);
        match &mut m.rep {
            Rep::Dense(m) => m.rows[i][j] = e,
            Rep::Sparse(m) => m.set(i, j, e),
        }
    }
}

/// `rref()` of an `SDM` over ZZ that holds elements of QQ only: SymPy never
/// asks the domain.
fn rref_of_fractions(m: &DomainMatrix) -> Option<(DomainMatrix, Vec<usize>)> {
    let Rep::Sparse(s) = &m.rep else { return None };
    let mut elements = s.map.values().flat_map(Row::values);
    if !s.domain.is_zz() || m.is_pure() || elements.any(|e| !matches!(e, El::Rat(_))) {
        return None;
    }
    let (mut r, pivots) = Sdm::new(s.map.clone(), s.shape, &Dom::QQ).rref();
    r.domain = Dom::ZZ;
    Some((r.into(), pivots))
}

/// The denominator that `rref_den` returns: in the domain of the matrix `r`,
/// or in that of the one it came from.
fn den_obj(r: &DomainMatrix, k: &Dom, den: El) -> Obj {
    let same = |d: &Dom| std::mem::discriminant(&d.zero()) == std::mem::discriminant(&den);
    if same(r.domain()) {
        elem(&r.domain().clone(), den)
    } else {
        elem(k, den)
    }
}

/// Pivots.
fn places(o: &Obj) -> Vec<usize> {
    let v = items(o).unwrap_or_else(|| not_ported("pivots of this type"));
    v.iter().map(size).collect()
}

/// The coefficients of a polynomial that a matrix is multiplied with.
fn factors_of(k: &Dom, o: &Obj) -> Vec<El> {
    let v = items(o).unwrap_or_else(|| not_ported("coefficients of this type"));
    v.iter().map(|e| factor(k, e)).collect()
}

type Slice = (Obj, Obj, Obj);

fn slices(m: &DomainMatrix, r: &Slice, c: &Slice) -> DomainMatrix {
    let (rows, cols) = m.shape();
    let rows: Vec<usize> = eval::slice_places(r, rows).collect();
    let cols: Vec<usize> = eval::slice_places(c, cols).collect();
    m.extract_slice(&rows, &cols)
}

/// The key of `M[i, j]`.
fn key_pair(key: &Obj) -> (Obj, Obj) {
    match key {
        Obj::Tuple(t) if t.len() == 2 => (t[0].clone(), t[1].clone()),
        Obj::Tuple(_) => raise(ErrorKind::ValueError, "expected a pair of indices"),
        _ => type_error("cannot unpack non-iterable object"),
    }
}

impl PyObject for MatrixObj {
    fn class(&self) -> &'static str {
        match (self.wrapper, self.m.borrow().fmt()) {
            (Wrapper::DomainMatrix, _) => DOMAIN_MATRIX,
            (Wrapper::Raw, Fmt::Dense) => DDM,
            (Wrapper::Raw, Fmt::Sparse) => SDM,
        }
    }

    fn as_any(&self) -> &dyn std::any::Any {
        self
    }

    fn text(&self) -> String {
        matrix_text(&self.m.borrow(), self.wrapper == Wrapper::DomainMatrix)
    }

    fn eq(&self, other: &Obj) -> bool {
        let m = self.m.borrow();
        if let Some(b) = as_matrix(other) {
            let b_m = b.m.borrow();
            return match (&m.rep, &b_m.rep) {
                _ if self.wrapper != b.wrapper => false,
                (Rep::Dense(x), Rep::Dense(y)) => {
                    // (`list.__eq__` and the domain; the shapes follow but
                    // for matrices without rows)
                    (self.raw() || x.shape == y.shape)
                        && x.domain == y.domain
                        && eval::py_eq(&rows_obj(&x.domain, &x.rows), &rows_obj(&y.domain, &y.rows))
                }
                (Rep::Sparse(x), Rep::Sparse(y)) => {
                    // (`dict.__eq__` does not look at the domain)
                    (self.raw() || (x.shape == y.shape && x.domain == y.domain))
                        && eval::py_eq(&map_obj(&x.domain, &x.map), &map_obj(&y.domain, &y.map))
                }
                _ => false,
            };
        }
        match (&m.rep, other) {
            (Rep::Sparse(s), Obj::Dict(_)) if self.raw() => {
                eval::py_eq(&map_obj(m.domain(), &s.map), other)
            }
            _ => false,
        }
    }

    fn truthy(&self) -> bool {
        let m = self.m.borrow();
        match &m.rep {
            // (an object without __len__ or __bool__)
            _ if !self.raw() => true,
            Rep::Dense(m) => !m.rows.is_empty(),
            Rep::Sparse(m) => !m.map.is_empty(),
        }
    }

    fn attribute(&self, name: &str) -> Option<Obj> {
        let m = self.m.borrow();
        match name {
            "shape" => return Some(shape_obj(m.shape())),
            "domain" => return Some(Obj::Domain(m.domain().clone())),
            _ => {}
        }
        if self.raw() {
            return self.raw_attribute(name);
        }
        match name {
            "rep" => Some(share(Wrapper::Raw, self)),
            "is_square" => Some(Obj::Bool(m.is_square())),
            _ => self.question(name),
        }
    }

    fn method(&self, name: &str, args: Args) -> Obj {
        if let ("__eq__", [other], true) = (name, args.pos.as_slice(), args.kw.is_empty())
            && as_matrix(other).is_some_and(|b| b.wrapper == self.wrapper)
        {
            return Obj::Bool(self.eq(other));
        }
        if !self.raw() && ONLY_RAW.contains(&name) {
            raise(
                ErrorKind::AttributeError,
                format!("'DomainMatrix' object has no attribute '{name}'"),
            );
        }
        let tried = if !self.m.borrow().is_pure() && self.moves(name) {
            let m = self.m.borrow();
            match name {
                "to_dense" => return wrap(m.to_dense()),
                "to_sparse" => return wrap(m.to_sparse()),
                _ => Err(args),
            }
        } else if self.raw() {
            self.raw_method(name, args)
        } else {
            self.own_method(name, args)
        };
        tried.unwrap_or_else(|args| self.shared_method(name, args))
    }

    fn subscript(&self, key: &Obj) -> Obj {
        let m = self.get();
        let k = m.domain();
        if self.raw() {
            let of = |o: &Obj, i: &Obj| eval::subscript(o, i);
            return match &m.rep {
                Rep::Dense(m) => of(&rows_obj(k, &m.rows), key),
                Rep::Sparse(m) => of(&map_obj(k, &m.map), key),
            };
        }
        let (i, j) = key_pair(key);
        let one = |o: &Obj, n: usize, what: &str| -> Vec<usize> {
            match o {
                Obj::Slice(s) => eval::slice_places(s, n).collect(),
                o => match crate::polys::matrices::place(small(o), n) {
                    Some(i) => vec![i],
                    None => raise(ErrorKind::IndexError, format!("{what} index out of range")),
                },
            }
        };
        if !matches!(i, Obj::Slice(_)) && !matches!(j, Obj::Slice(_)) {
            let (i, j) = self.check_place(small(&i), small(&j));
            return wrap_scalar(m.get(i, j), k);
        }
        let (rows, cols) = m.shape();
        let rows = one(&i, rows, "Row");
        wrap(m.extract_slice(&rows, &one(&j, cols, "Column")))
    }

    fn set_item(&self, key: &Obj, value: &Obj) {
        if self.raw() {
            // (a DDM is a list of its rows, an SDM a dict)
            let mut m = self.m.borrow_mut();
            let k = m.domain().clone();
            let i = small(key);
            match &mut m.rep {
                Rep::Dense(m) => {
                    let row = read_rows(&k, &Obj::list(vec![value.clone()]));
                    let Some(place) = crate::polys::matrices::place(i, m.rows.len()) else {
                        raise(ErrorKind::IndexError, "list assignment index out of range")
                    };
                    match row.map(|mut r| r.remove(0)) {
                        Some(row) if row.len() == m.shape.1 => m.rows[place] = row,
                        _ => not_ported("a DDM with a row of another kind"),
                    }
                }
                Rep::Sparse(m) => {
                    let row = read_map(&k, &dict(vec![(int(0), value.clone())]));
                    let row = row.into_iter().next().expect("one row").1;
                    let i = usize::try_from(i)
                        .unwrap_or_else(|_| not_ported("a negative row of an SDM"));
                    m.map.insert(i, row);
                }
            }
            return;
        }
        let (i, j) = key_pair(key);
        let k = self.m.borrow().domain().clone();
        let of_type = match value {
            Obj::Expr(e) if k.is_exraw() => e.is_a(crate::generated::Tag::Expr),
            v => own_domain(v).is_some_and(|(k0, _)| k0 == k),
        };
        if !of_type {
            type_error("");
        }
        match (&i, &j) {
            (Obj::Int(_), Obj::Int(_)) => self.set(small(&i), small(&j), value),
            _ => raise(ErrorKind::NotImplementedError, ""),
        }
    }

    fn length(&self) -> usize {
        let m = self.m.borrow();
        match &m.rep {
            _ if !self.raw() => type_error("object of type 'DomainMatrix' has no len()"),
            Rep::Dense(m) => m.rows.len(),
            Rep::Sparse(m) => m.map.len(),
        }
    }

    fn iterate(&self) -> Vec<Obj> {
        let m = self.m.borrow();
        match &m.rep {
            // (__getitem__ with 0 fails to unpack it)
            _ if !self.raw() => type_error("cannot unpack non-iterable int object"),
            Rep::Dense(d) => d.rows.iter().map(|r| row_obj(m.domain(), r)).collect(),
            Rep::Sparse(m) => m.map.keys().map(|i| int(*i)).collect(),
        }
    }
}

// ---------------------------------------------------------------------------
// DomainScalar

impl Scalar {
    fn with(&self, e: El) -> Obj {
        wrap_scalar(e, &self.domain)
    }

    /// Both elements in one domain.
    fn unify(&self, other: &Scalar) -> (Dom, El, El) {
        let k = self.domain.unify(&other.domain);
        let a = k.convert_from(&self.element, &self.domain);
        let b = k.convert_from(&other.element, &other.domain);
        (k, a, b)
    }
}

impl PyObject for Scalar {
    fn class(&self) -> &'static str {
        DOMAIN_SCALAR
    }

    fn as_any(&self) -> &dyn std::any::Any {
        self
    }

    fn text(&self) -> String {
        scalar_text(&self.element, &self.domain)
    }

    fn eq(&self, other: &Obj) -> bool {
        as_scalar(other).is_some_and(|b| self.element == b.element && self.domain == b.domain)
    }

    fn truthy(&self) -> bool {
        self.element.truthy()
    }

    fn attribute(&self, name: &str) -> Option<Obj> {
        match name {
            "element" => Some(elem(&self.domain, self.element.clone())),
            "domain" => Some(Obj::Domain(self.domain.clone())),
            _ => None,
        }
    }

    fn method(&self, name: &str, mut args: Args) -> Obj {
        match name {
            "to_sympy" => Obj::Expr(to_sympy(&self.domain, &self.element)),
            "to_domain" | "convert_to" => {
                let [k] = args.bind(["domain"], 1);
                let k = domain_of(&k.expect("required"));
                wrap_scalar(k.convert_from(&self.element, &self.domain), &k)
            }
            "unify" => {
                let [other] = args.bind(["other"], 1);
                let other = other.expect("required");
                let Some(other) = as_scalar(&other) else {
                    not_ported("DomainScalar.unify with another object")
                };
                let (k, a, b) = self.unify(other);
                Obj::tuple(vec![wrap_scalar(a, &k), wrap_scalar(b, &k)])
            }
            "is_zero" => Obj::Bool(self.element == self.domain.zero()),
            "is_one" => Obj::Bool(self.element == self.domain.one()),
            "new" | "from_sympy" => class_method(DOMAIN_SCALAR, name, args)
                .unwrap_or_else(|_| unreachable!("a class method")),
            _ => not_ported(format!("DomainScalar.{name}")),
        }
    }
}

fn scalar_binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    let (x, y) = (as_scalar(a), as_scalar(b));
    if let (Kind::Pow, Some(x)) = (op, x) {
        let Obj::Int(_) = b else { return None };
        return Some(x.with(x.domain.pow(&x.element, small(b))));
    }
    let whole;
    let (x, y) = match (x, y) {
        (Some(x), Some(y)) => (x, y),
        (Some(x), None) if op == Kind::Mult => {
            let Obj::Int(n) = b else { return None };
            whole = Scalar {
                element: El::Int(n.clone()),
                domain: Dom::ZZ,
            };
            (x, &whole)
        }
        _ => return None,
    };
    let (k, x, y) = x.unify(y);
    let e = match op {
        Kind::Add => k.add(&x, &y),
        Kind::Sub => k.sub(&x, &y),
        Kind::Mult => k.mul(&x, &y),
        Kind::FloorDiv => k.quo(&x, &y),
        Kind::Mod => k.rem(&x, &y),
        _ => return None,
    };
    Some(wrap_scalar(e, &k))
}

// ---------------------------------------------------------------------------
// operators

/// `B in A.domain`.
fn in_domain(k: &Dom, o: &Obj) -> bool {
    !matches!(o, Obj::Py(_)) && polyobj::contains(&Obj::Domain(k.clone()), o)
}

fn matrix_binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    let (x, y) = (as_matrix(a), as_matrix(b));
    let raw = x.is_some_and(MatrixObj::raw) || y.is_some_and(MatrixObj::raw);
    if let (Some(x), Some(y)) = (x, y) {
        if x.wrapper != y.wrapper {
            return None;
        }
        let (p, q) = (x.loose(), y.loose());
        if !raw {
            return Some(wrap(match op {
                Kind::Add => p.plus(&q),
                Kind::Sub => p.minus(&q),
                Kind::Mult => p.times(&q),
                _ => return None,
            }));
        }
        let name = match (op, p.fmt()) {
            (Kind::Add, _) => "add",
            (Kind::Sub, _) => "sub",
            (Kind::Mult, Fmt::Sparse) | (Kind::MatMult, Fmt::Dense) => "matmul",
            _ => return None,
        };
        if p.fmt() != q.fmt() {
            return None;
        }
        return Some(wrap_rep(MatrixObj::raw_op(&p, name, &q, true)));
    }
    let (m, other, reverse) = match (x, y) {
        (Some(m), _) => (m, b, false),
        (_, Some(m)) => (m, a, true),
        _ => return None,
    };
    let p = m.loose();
    let k = p.domain();
    match op {
        Kind::Mult if in_domain(k, other) => {
            let e = factor(k, other);
            // (these numbers of the domain are not equal to an int)
            let unequal =
                matches!(other, Obj::Int(_)) && matches!(k, Dom::ZZI | Dom::QQI | Dom::Alg(_));
            if unequal && !raw && (e == k.zero() || e == k.one()) {
                return Some(m.wrap(if reverse { p.rmul(&e) } else { p.mul(&e) }));
            }
            Some(m.wrap(match (raw, reverse) {
                (false, false) => p.scalarmul(&e),
                (false, true) => p.rscalarmul(&e),
                (true, true) if p.fmt() == Fmt::Sparse => p.rmul(&e),
                (true, _) => p.mul(&e),
            }))
        }
        Kind::Mult if !raw => {
            let s = as_scalar(other)?;
            let u = k.unify(&s.domain);
            let e = u.convert_from(&s.element, &s.domain);
            let p = p.convert_to(&u);
            Some(wrap(if reverse {
                p.rscalarmul(&e)
            } else {
                p.scalarmul(&e)
            }))
        }
        Kind::Div if !raw && !reverse => {
            if let Some(s) = as_scalar(other) {
                return Some(wrap(p.div(&s.element, &s.domain)));
            }
            if let Obj::Int(n) = other {
                return Some(wrap(p.div(&El::Int(n.clone()), &Dom::ZZ)));
            }
            if k.is_field() && in_domain(k, other) {
                return Some(wrap(p.div(&polyobj::convert(k, other), k)));
            }
            None
        }
        Kind::Pow if !raw && !reverse => match other {
            Obj::Int(_) => Some(wrap(p.pow(small(other)))),
            _ => None,
        },
        _ => None,
    }
}

fn binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    let scalar = |o| as_scalar(o).is_some();
    let matrix = |o| as_matrix(o).is_some();
    if matrix(a) || matrix(b) {
        return Some(matrix_binop(op, a, b).unwrap_or_else(|| eval::unsupported(op, a, b)));
    }
    if scalar(a) || scalar(b) {
        return Some(scalar_binop(op, a, b).unwrap_or_else(|| eval::unsupported(op, a, b)));
    }
    None
}

/// `divmod(a, b)` of two `DomainScalar`s.
pub(super) fn divmod(a: &Obj, b: &Obj) -> Option<Obj> {
    if as_scalar(a).is_none() && as_scalar(b).is_none() {
        return None;
    }
    let (Some(x), Some(y)) = (as_scalar(a), as_scalar(b)) else {
        type_error("unsupported operand type(s) for divmod()");
    };
    let (k, x, y) = x.unify(y);
    let (q, r) = k.div(&x, &y);
    Some(Obj::tuple(vec![wrap_scalar(q, &k), wrap_scalar(r, &k)]))
}

fn unary(op: Kind, a: &Obj) -> Option<Obj> {
    if let Some(s) = as_scalar(a) {
        return match op {
            Kind::USub => Some(s.with(s.domain.neg(&s.element))),
            Kind::UAdd => Some(s.with(s.element.clone())),
            _ => type_error("bad operand type for unary operator"),
        };
    }
    let m = as_matrix(a)?;
    match op {
        Kind::USub => Some(m.wrap(m.loose().neg())),
        _ => type_error("bad operand type for unary operator"),
    }
}

/// `str(o)` and `repr(o)`.
pub(super) fn py_str(o: &Obj, repr: bool) -> Option<String> {
    let whole = as_matrix(o).is_some_and(|m| !m.raw());
    let text = |e: &El, k: &Dom| elem_text(k, e, repr && !whole);
    if let Some(s) = as_scalar(o) {
        return Some(elem_text(&s.domain, &s.element, true));
    }
    let m = as_matrix(o)?;
    let (whole, m) = (!m.raw(), m.m.borrow());
    let k = m.domain();
    let rows: String = match &m.rep {
        Rep::Dense(m) => {
            let row = |r: &Vec<El>| {
                let items: Vec<String> = r.iter().map(|e| text(e, k)).collect();
                format!("[{}]", items.join(", "))
            };
            let rows: Vec<String> = m.rows.iter().map(row).collect();
            format!("[{}]", rows.join(", "))
        }
        Rep::Sparse(m) => {
            let row = |(i, r): (&usize, &Row)| {
                let items = r.iter().map(|(j, e)| format!("{j}: {}", text(e, k)));
                format!("{i}: {{{}}}", items.collect::<Vec<_>>().join(", "))
            };
            let rows: Vec<String> = m.map.iter().map(row).collect();
            format!("{{{}}}", rows.join(", "))
        }
    };
    let (a, b) = m.shape();
    let class = match m.fmt() {
        _ if whole => "DomainMatrix",
        Fmt::Dense => "DDM",
        Fmt::Sparse => "SDM",
    };
    if !whole && !repr {
        return Some(rows);
    }
    let k = crate::printing::obj_from_py(&Obj::Domain(k.clone()));
    Some(format!("{class}({rows}, ({a}, {b}), {k})"))
}

/// `hasattr(o, name)` for a matrix, as far as SymPy's tests ask.
pub(super) fn hasattr(o: &Obj, name: &str) -> Option<bool> {
    as_matrix(o)?;
    matches!(name, "shape" | "domain").then_some(true)
}

/// `dict(o)` of an `SDM`, a `PolyElement` or a plain dict.
pub(crate) fn entries(o: &Obj) -> Option<Obj> {
    if let Obj::Dict(d) = o {
        return Some(dict(d.borrow().to_vec()));
    }
    if let Obj::Elem(e) = o
        && let El::Poly(p) = &e.1
    {
        let k = &p.ring.domain;
        let terms = p.d.iter();
        return Some(dict(
            terms
                .map(|(m, c)| (polyobj::monom_obj(m), elem(k, c.clone())))
                .collect(),
        ));
    }
    if let Obj::Py(p) = o
        && let Some(d) = p.as_any().downcast_ref::<super::ext::DefaultDict>()
    {
        return Some(dict(d.0.borrow().to_vec()));
    }
    let m = as_matrix(o)?.m.borrow();
    match &m.rep {
        Rep::Sparse(s) => Some(map_obj(m.domain(), &s.map)),
        Rep::Dense(_) => None,
    }
}

/// `isinstance(o, class)`, for an object of this file.
pub(super) fn isinstance(o: &Obj, class: &str) -> Option<bool> {
    if as_scalar(o).is_some() {
        return Some(matches!(class, DOMAIN_SCALAR | "builtins.object"));
    }
    let m = as_matrix(o)?;
    let own = m.class();
    Some(
        class == own
            || class == "builtins.object"
            || (own == DDM && class == "builtins.list")
            || (own == SDM && class == "builtins.dict"),
    )
}

// ---------------------------------------------------------------------------
// classes and functions

/// `DomainMatrix.from_rep(rep)`.
fn class_from_rep(rep: &Obj) -> Obj {
    match as_matrix(rep) {
        Some(m) if m.raw() => {
            m.loose();
            share(Wrapper::DomainMatrix, m)
        }
        _ => type_error("rep should be of type DDM or SDM"),
    }
}

/// The constructors: `DDM(rows, shape, domain)` with a list of lists.
fn new_dense(rows: &Obj, shape: &Obj, k: &Dom) -> DomainMatrix {
    let bad = || -> ! {
        raise(
            ErrorKind::DMBadInputError,
            "rowslist must be a list of lists",
        )
    };
    let Some(rows) = read_rows(k, rows) else {
        bad()
    };
    Ddm::new(rows, shape_of(shape), k).into()
}

fn new_sparse(rows: &Obj, shape: &Obj, k: &Dom) -> DomainMatrix {
    if let Obj::List(_) = rows {
        // (`dict` takes a list of pairs)
        let pairs = dispatch::iterate(rows);
        let keys: Vec<Obj> = pairs
            .iter()
            .filter_map(|p| dispatch::iterate(p).first().cloned())
            .collect();
        let m = shape_of(shape).0 as i64;
        if keys.iter().any(|i| !(0..m).contains(&small(i))) {
            raise(ErrorKind::DMBadInputError, "Row out of range");
        }
        not_ported("an SDM from a list of pairs");
    }
    Sdm::new(read_map(k, rows), shape_of(shape), k).into()
}

fn is_dict(o: &Obj) -> bool {
    match o {
        Obj::Dict(_) => true,
        Obj::Py(p) => p
            .as_any()
            .downcast_ref::<super::ext::DefaultDict>()
            .is_some(),
        _ => false,
    }
}

/// `DomainMatrix.from_list(rows, domain)`.
fn from_list(rows: &Obj, k: &Dom) -> DomainMatrix {
    let rows = dispatch::iterate(rows);
    let rows: Vec<Vec<Obj>> = rows.iter().map(dispatch::iterate).collect();
    let cols = rows.first().map_or(0, Vec::len);
    let conv = |e: &Obj| {
        let v = match e {
            Obj::Tuple(t) => polyobj::call_domain(k, t),
            e => polyobj::call_domain(k, std::slice::from_ref(e)),
        };
        element(k, &v)
    };
    let rows: Rows = rows.iter().map(|r| r.iter().map(conv).collect()).collect();
    let shape = (rows.len(), cols);
    DomainMatrix::dense(rows, shape, k)
}

/// `DomainMatrix.from_dict_sympy(m, n, dod, **opts)` from its items.
fn from_items(shape: Shape, items: &[((usize, usize), Expr)], opt: &Options) -> DomainMatrix {
    let v: Vec<Expr> = items.iter().map(|(_, e)| e.clone()).collect();
    let (k, v) = construct_domain(&v, opt);
    let mut map = Map::new();
    for (((i, j), _), e) in items.iter().zip(v) {
        map.setdefault_with(*i, Row::new).insert(*j, e);
    }
    Sdm::new(map, shape, &k).into()
}

/// A class method, `class.name(*args)`.
fn class_method(class: &str, name: &str, mut args: Args) -> Result<Obj, Args> {
    let raw = class != DOMAIN_MATRIX;
    let fmt = if class == DDM {
        Fmt::Dense
    } else {
        Fmt::Sparse
    };
    let out = |m: DomainMatrix| {
        if raw {
            wrap_rep(m.to_fmt(fmt))
        } else {
            wrap(m)
        }
    };
    let required = |o: Option<Obj>| o.expect("required");
    if class == DOMAIN_SCALAR {
        return Ok(match name {
            "new" => {
                let [e, k] = args.bind(["element", "domain"], 2);
                let k = domain_of(&required(k));
                wrap_scalar(element(&k, &required(e)), &k)
            }
            "from_sympy" => {
                let [e] = args.bind(["expr"], 1);
                let (k, mut v) =
                    construct_domain(&[sympify_expr(&required(e))], &Options::default());
                wrap_scalar(v.remove(0), &k)
            }
            _ => return Err(args),
        });
    }
    Ok(match name {
        "eye" => {
            let [s, k] = args.bind([if class == DDM { "size" } else { "shape" }, "domain"], 2);
            out(DomainMatrix::eye(
                shape_or_size(&required(s)),
                &domain_of(&required(k)),
            ))
        }
        "zeros" => {
            let _ = args.take("fmt");
            let [s, k] = args.bind(["shape", "domain"], 2);
            out(DomainMatrix::zeros(
                shape_of(&required(s)),
                &domain_of(&required(k)),
            ))
        }
        "ones" => {
            let [s, k] = args.bind(["shape", "domain"], 2);
            out(DomainMatrix::ones(
                shape_of(&required(s)),
                &domain_of(&required(k)),
            ))
        }
        "diag" => {
            let [d, k, s] = args.bind(["diagonal", "domain", "shape"], 2);
            let k = domain_of(&required(k));
            let shape = given(s).map(|s| shape_of(&s));
            out(DomainMatrix::diag(&elements(&k, &required(d)), &k, shape))
        }
        "from_list_flat" => {
            let [e, s, k] = args.bind(["elements", "shape", "domain"], 3);
            let (e, k) = (required(e), domain_of(&required(k)));
            if class != SDM && list_items(&e).is_none() {
                raise(ErrorKind::AssertionError, "");
            }
            let (e, s) = (elements(&k, &e), shape_of(&required(s)));
            if class == SDM {
                wrap_rep(Sdm::from_list_flat(&e, s, &k).into())
            } else {
                out(Ddm::from_list_flat(&e, s, &k).into())
            }
        }
        "from_dod" => {
            let [d, s, k] = args.bind(["dod", "shape", "domain"], 3);
            let (k, s) = (domain_of(&required(k)), shape_of(&required(s)));
            let map = read_map(&k, &required(d));
            if class == DDM {
                check_assigned(map.iter().flat_map(|(i, r)| r.keys().map(|j| (*i, *j))), s);
            }
            let m = Sdm::new(map, s, &k);
            out(DomainMatrix::from_dok(m.items(), s, &k))
        }
        "from_dok" => {
            let [d, s, k] = args.bind(["dok", "shape", "domain"], 3);
            let k = domain_of(&required(k));
            let (items, s) = (read_dok(&k, &required(d)), shape_of(&required(s)));
            if class == DDM {
                check_assigned(items.iter().map(|(p, _)| *p), s);
            }
            out(DomainMatrix::from_dok(items, s, &k))
        }
        "from_flat_nz" if raw => {
            let [e, data, k] = args.bind(["elements", "data", "domain"], 3);
            let k = domain_of(&required(k));
            let (places, shape) = read_data(&required(data));
            let items = places.into_iter().zip(elements(&k, &required(e)));
            out(DomainMatrix::from_dok(items, shape, &k))
        }
        "from_ddm" if raw => {
            let [m] = args.bind(["other"], 1);
            let m = required(m);
            match as_matrix(&m) {
                Some(m) if m.raw() => out(m.loose()),
                _ => not_ported("from_ddm of another object"),
            }
        }
        "from_list" if class == DDM => {
            let [r, s, k] = args.bind(["rowslist", "shape", "domain"], 3);
            wrap_rep(new_dense(
                &required(r),
                &required(s),
                &domain_of(&required(k)),
            ))
        }
        "new" if class == SDM => {
            let [r, s, k] = args.bind(["sdm", "shape", "domain"], 3);
            wrap_rep(new_sparse(
                &required(r),
                &required(s),
                &domain_of(&required(k)),
            ))
        }
        "from_list" if raw => {
            let [r, s, k] = args.bind(["ddm", "shape", "domain"], 3);
            let (r, k) = (required(r), domain_of(&required(k)));
            let rows = match as_matrix(&r) {
                Some(m) => m.loose().to_list(),
                None => read_rows(&k, &r).unwrap_or_else(|| type_error("expected rows")),
            };
            wrap_rep(Sdm::from_list(&rows, shape_of(&required(s)), &k).into())
        }
        "from_list" => {
            let [r, k] = args.bind(["rows", "domain"], 2);
            wrap(from_list(&required(r), &domain_of(&required(k))))
        }
        "from_rep" => {
            let [rep] = args.bind(["rep"], 1);
            class_from_rep(&required(rep))
        }
        "from_list_sympy" => {
            let opt = options(&mut args);
            let [m, n, rows] = args.bind(["nrows", "ncols", "rows"], 3);
            let (m, n) = (size(&required(m)), size(&required(n)));
            let rows = dispatch::iterate(&required(rows));
            let rows: Vec<Vec<Obj>> = rows.iter().map(dispatch::iterate).collect();
            if rows.len() != m || rows.iter().any(|r| r.len() != n) {
                raise(ErrorKind::AssertionError, "");
            }
            let flat: Vec<Expr> = rows.iter().flatten().map(sympify_strict).collect();
            let (k, flat) = construct_domain(&flat, &opt);
            wrap(Ddm::from_list_flat(&flat, (m, n), &k).into())
        }
        "from_dict_sympy" => {
            let opt = options(&mut args);
            let [m, n, d] = args.bind(["nrows", "ncols", "elemsdict"], 3);
            let shape = (size(&required(m)), size(&required(n)));
            let Obj::Dict(d) = required(d) else {
                type_error("expected a dict")
            };
            let mut found = vec![];
            for (i, row) in d.borrow().iter() {
                let Obj::Dict(row) = row else {
                    type_error("expected a dict")
                };
                found.extend(
                    row.borrow()
                        .iter()
                        .map(|(j, e)| (small(i), small(j), e.clone())),
                );
            }
            let outside = |i: i64, n: usize| i < 0 || i as usize >= n;
            if d.borrow().iter().any(|(i, _)| outside(small(i), shape.0)) {
                raise(ErrorKind::DMBadInputError, "Row out of range");
            }
            if found.iter().any(|(_, j, _)| outside(*j, shape.1)) {
                raise(ErrorKind::DMBadInputError, "Column out of range");
            }
            let found: Vec<_> = found
                .iter()
                .map(|(i, j, e)| ((*i as usize, *j as usize), sympify_strict(e)))
                .collect();
            wrap(from_items(shape, &found, &opt))
        }
        "from_Matrix" => {
            let fmt = args.take("fmt");
            let opt = options(&mut args);
            let [m, f] = args.bind(["M", "fmt"], 1);
            let Some(m) = super::matobj::matrix(&required(m)) else {
                not_ported("DomainMatrix.from_Matrix of another object")
            };
            let shape = (m.rows(), m.cols());
            if string(fmt.or(f)).as_deref() == Some("dense") {
                let (k, flat) = construct_domain(&m.rep.to_flat(), &opt);
                wrap(Ddm::from_list_flat(&flat, shape, &k).into())
            } else {
                let items: Vec<_> = m.rep.items().map(|(p, e)| (p, e.clone())).collect();
                wrap(from_items(shape, &items, &opt))
            }
        }
        "get_domain" => {
            let opt = options(&mut args);
            let [v] = args.bind(["items_sympy"], 1);
            let v = dispatch::iterate(&required(v));
            let v: Vec<Expr> = v.iter().map(sympify_expr).collect();
            let (k, v) = construct_domain(&v, &opt);
            Obj::tuple(vec![Obj::Domain(k.clone()), row_obj(&k, &v)])
        }
        _ => return Err(args),
    })
}

/// The rows a function of `dense.py` works on, with their domain.
struct Work {
    rows: Rows,
    k: Dom,
}

impl Work {
    /// `k` is the domain if the function is told it.
    fn new(o: &Obj, k: Option<&Dom>) -> Work {
        if let Some(m) = as_matrix(o) {
            let m = m.get();
            return Work {
                k: m.domain().clone(),
                rows: m.to_list(),
            };
        }
        let first = || {
            let rows = list_items(o)?;
            let row = list_items(rows.first()?)?;
            Some(match row.first()? {
                Obj::Expr(_) => exraw_domain(),
                e => own_domain(e)?.0,
            })
        };
        let k = k.cloned().or_else(first).unwrap_or(Dom::ZZ);
        let rows = read_rows(&k, o).unwrap_or_else(|| type_error("expected a list of lists"));
        Work { rows, k }
    }

    /// Writes the rows back to where they came from.
    fn store(self, o: &Obj) {
        if let Some(m) = as_matrix(o) {
            if let Rep::Dense(d) = &mut m.m.borrow_mut().rep {
                d.rows = self.rows;
            }
            return;
        }
        let Obj::List(l) = o else { return };
        let rows = rows_obj(&self.k, &self.rows);
        let new = list_items(&rows).expect("a list");
        let mut l = l.borrow_mut();
        if l.len() != new.len() {
            *l = new;
            return;
        }
        for (old, new) in l.iter_mut().zip(new) {
            match (&*old, &new) {
                (Obj::List(a), Obj::List(b)) => {
                    let b = b.borrow().clone();
                    *a.borrow_mut() = b;
                }
                _ => *old = new,
            }
        }
    }
}

/// The functions of `dense.py`.
fn dense(name: &str, mut args: Args) -> Result<Obj, Args> {
    let required = |o: Option<Obj>| o.expect("required");
    let swaps_of = |o: &Obj| -> Vec<Shape> {
        let v = items(o).unwrap_or_default();
        v.iter().map(shape_of).collect()
    };
    Ok(match name {
        "ddm_transpose" => {
            let [a] = args.bind(["matrix"], 1);
            let w = Work::new(&required(a), None);
            rows_obj(&w.k, &ddm::transpose(&w.rows))
        }
        "ddm_iadd" | "ddm_isub" => {
            let [a, b] = args.bind(["a", "b"], 2);
            let (a, b) = (required(a), required(b));
            let mut w = Work::new(&a, None);
            let b = Work::new(&b, Some(&w.k));
            for (ai, bi) in w.rows.iter_mut().zip(&b.rows) {
                for (x, y) in ai.iter_mut().zip(bi) {
                    *x = if name == "ddm_iadd" {
                        w.k.add(x, y)
                    } else {
                        w.k.sub(x, y)
                    };
                }
            }
            w.store(&a);
            Obj::None
        }
        "ddm_ineg" => {
            let [a] = args.bind(["a"], 1);
            let a = required(a);
            let mut w = Work::new(&a, None);
            let k = w.k.clone();
            w.rows.iter_mut().flatten().for_each(|e| *e = k.neg(e));
            w.store(&a);
            Obj::None
        }
        "ddm_imul" | "ddm_irmul" => {
            let [a, b] = args.bind(["a", "b"], 2);
            let a = required(a);
            let mut w = Work::new(&a, None);
            let k = w.k.clone();
            let b = factor(&k, &required(b));
            for e in w.rows.iter_mut().flatten() {
                *e = if name == "ddm_imul" {
                    k.mul(e, &b)
                } else {
                    k.mul(&b, e)
                };
            }
            w.store(&a);
            Obj::None
        }
        "ddm_imatmul" => {
            let [a, b, c] = args.bind(["a", "b", "c"], 3);
            let a = required(a);
            let mut w = Work::new(&a, None);
            let k = w.k.clone();
            let b = Work::new(&required(b), Some(&k)).rows;
            let c = required(c);
            let is_none =
                |r: &Obj| list_items(r).is_some_and(|r| matches!(r.first(), Some(Obj::None)));
            if list_items(&c).is_some_and(|c| c.iter().any(is_none)) {
                type_error("unsupported operand type(s) for *: 'PythonMPQ' and 'NoneType'");
            }
            let c = Work::new(&c, Some(&k)).rows;
            ddm::imatmul(&mut w.rows, &b, &c, &k);
            w.store(&a);
            Obj::None
        }
        "ddm_irref" => {
            let [a, partial] = args.bind(["a", "_partial_pivot"], 1);
            let a = required(a);
            let mut w = Work::new(&a, None);
            let k = w.k.clone();
            if k.is_zz()
                && !w.rows.is_empty()
                && matches!(a, Obj::List(_))
                && !flag(partial.clone(), false)
            {
                let path = "sympy.polys.matrices.dense._irref_of_numbers";
                let f = super::pyrun::library::python_object(path).expect("it is there");
                return Ok(super::eval::call(&f, vec![a], vec![]));
            }
            let pivots = ddm::irref(&mut w.rows, &k, flag(partial, false));
            w.store(&a);
            Obj::list(ints(&pivots))
        }
        "ddm_irref_den" => {
            let [a, k] = args.bind(["a", "K"], 2);
            let (a, k) = (required(a), domain_of(&required(k)));
            let mut w = Work::new(&a, Some(&k));
            let (den, pivots) = ddm::irref_den(&mut w.rows, &k);
            w.store(&a);
            Obj::tuple(vec![elem(&k, den), Obj::list(ints(&pivots))])
        }
        "ddm_idet" => {
            let [a, k] = args.bind(["a", "K"], 2);
            let (a, k) = (required(a), domain_of(&required(k)));
            let mut w = Work::new(&a, Some(&k));
            let strange = |e: &El| match w.rows.len() {
                // (nothing is divided)
                0..=2 => elements_differ(e, &k) && !tolerated(e, &k),
                _ => elements_differ(e, &k),
            };
            if w.rows.iter().flatten().any(strange) {
                not_ported("ddm_idet of elements of another domain");
            }
            let det = ddm::idet(&mut w.rows, &k);
            w.store(&a);
            elem(&k, det)
        }
        "ddm_iinv" => {
            let [ainv, a, k] = args.bind(["ainv", "a", "K"], 3);
            let k = domain_of(&required(k));
            if !k.is_field() {
                raise(ErrorKind::DMDomainError, "Not a field");
            }
            let w = Work::new(&required(a), Some(&k));
            if let Some(rows) = ddm::iinv(&w.rows, &k) {
                Work { rows, k }.store(&required(ainv));
            }
            Obj::None
        }
        "ddm_ilu_split" => {
            let [l, u, k] = args.bind(["L", "U", "K"], 3);
            let (l, u, k) = (required(l), required(u), domain_of(&required(k)));
            let (mut wl, mut wu) = (Work::new(&l, Some(&k)), Work::new(&u, Some(&k)));
            let swaps = ddm::ilu_split(&mut wl.rows, &mut wu.rows, &k);
            wl.store(&l);
            wu.store(&u);
            Obj::list(pairs(&swaps))
        }
        "ddm_ilu" => {
            let [a] = args.bind(["a"], 1);
            let a = required(a);
            let mut w = Work::new(&a, None);
            let k = w.k.clone();
            let swaps = ddm::ilu(&mut w.rows, &k);
            w.store(&a);
            Obj::list(pairs(&swaps))
        }
        "ddm_ilu_solve" => {
            let [x, l, u, swaps, b] = args.bind(["x", "L", "U", "swaps", "b"], 5);
            let (x, b) = (required(x), required(b));
            let u = Work::new(&required(u), None);
            let k = u.k;
            let l = Work::new(&required(l), Some(&k)).rows;
            let b = Work::new(&b, Some(&k)).rows;
            // (whatever is in `x` so far, it is not read)
            let rows = items(&x).unwrap_or_default();
            let rows = rows.iter().map(|r| {
                let row = items(r).unwrap_or_default();
                Obj::list(row.iter().map(|_| elem(&k, k.zero())).collect())
            });
            let rows = Obj::list(rows.collect());
            let read = if as_matrix(&x).is_some() { &x } else { &rows };
            let mut w = Work::new(read, Some(&k));
            ddm::ilu_solve(
                &mut w.rows,
                &l,
                &u.rows,
                &swaps_of(&required(swaps)),
                &b,
                &k,
            );
            w.store(&x);
            Obj::None
        }
        "ddm_berk" => {
            let [m, k] = args.bind(["M", "K"], 2);
            let k = domain_of(&required(k));
            let w = Work::new(&required(m), Some(&k));
            rows_obj(&k, &ddm::berk(&w.rows, &k))
        }
        _ => return Err(args),
    })
}

/// The dict of a sparse matrix that a function of `sdm.py` gets.
fn sparse_map(o: &Obj, k: Option<&Dom>) -> (Map, Dom) {
    if let Some(m) = as_matrix(o) {
        let m = m.get();
        return (m.to_sdm().map, m.domain().clone());
    }
    let k = k.cloned().unwrap_or_else(|| {
        let Obj::Dict(d) = o else {
            type_error("expected a dict")
        };
        let d = d.borrow();
        let first = d.first().and_then(|(_, r)| match r {
            Obj::Dict(r) => r.borrow().first().map(|(_, e)| e.clone()),
            _ => None,
        });
        match first {
            None => Dom::ZZ,
            Some(e) => match own_domain(&e) {
                Some((k, _)) => k,
                None => not_ported("a sparse matrix of these elements"),
            },
        }
    });
    (read_map(&k, o), k)
}

thread_local! {
    /// The default of `l` in `dom_eigenvects(A, l=Dummy('lambda'))`.
    static LAMBDA: Expr = crate::symbol::dummy(Some("lambda"), &[]);
}

/// The argument of `dom_eigenvects`. (Integers that a matrix over QQ holds
/// become elements of QQ in every step of it.)
/// `m` with its integers as elements of its domain QQ.
fn converted(m: DomainMatrix) -> DomainMatrix {
    if m.is_pure() {
        return m;
    }
    let k = m.domain();
    if !k.is_qq() || matches!(m.rep, Rep::Sparse(_)) {
        not_ported("computing with a matrix that holds elements of another domain");
    }
    let one = |e: &El| match e {
        El::Int(_) => k.convert(e, &Dom::ZZ),
        e => e.clone(),
    };
    let rows = m.to_list();
    let rows = rows.iter().map(|r| r.iter().map(one).collect()).collect();
    DomainMatrix::dense(rows, m.shape(), k)
}

fn eigen_matrix(o: &Obj) -> DomainMatrix {
    if let Some(m) = as_matrix(o) {
        let m = m.m.borrow();
        if m.domain().is_qq() && !m.is_pure() {
            let k = m.domain();
            let row = |r: Vec<El>| r.iter().map(|e| k.convert(e, &Dom::ZZ)).collect();
            let rows = m.to_list().into_iter().map(row).collect();
            return DomainMatrix::dense(rows, m.shape(), k);
        }
    }
    need(Some(o.clone()))
}

fn eigen_obj(a: &DomainMatrix, l: Option<Obj>) -> Obj {
    let l = match &l {
        Some(l) => sympify_expr(l),
        None => LAMBDA.with(Expr::clone),
    };
    let (rational, algebraic) = eigen::dom_eigenvects(a, &l);
    let several = |(k, minpoly, multiplicity, vectors): eigen::Algebraic| {
        let minpoly = eigen::minpoly_of(&k, &minpoly);
        Obj::tuple(vec![
            Obj::Domain(k),
            Obj::Expr(minpoly.expr()),
            Obj::Int(multiplicity.into()),
            wrap(vectors),
        ])
    };
    let one = |(k, value, multiplicity, vectors): eigen::Rational| {
        Obj::tuple(vec![
            Obj::Domain(k.clone()),
            elem(&k, value),
            Obj::Int(multiplicity.into()),
            wrap(vectors),
        ])
    };
    Obj::tuple(vec![
        Obj::list(rational.into_iter().map(one).collect()),
        Obj::list(algebraic.into_iter().map(several).collect()),
    ])
}

/// The expressions in a list or a set.
fn exprs(o: &Obj) -> Vec<Expr> {
    match o {
        Obj::Set(v) => v.iter().map(sympify_expr).collect(),
        o => dispatch::iterate(o).iter().map(sympify_expr).collect(),
    }
}

/// What `_lin_eq2dict` returns.
fn linear_parts(found: Option<(Expr, rsympy_num::PyDict<Expr, Expr>)>) -> Obj {
    let Some((coeff, terms)) = found else {
        raise(ErrorKind::PolyNonlinearError, "nonlinear term")
    };
    let terms = terms.into_iter();
    let terms = terms.map(|(s, c)| (Obj::Expr(s), Obj::Expr(c))).collect();
    Obj::tuple(vec![Obj::Expr(coeff), dict(terms)])
}

/// `_collect_factors(factors_list)`: the exponents of equal factors added,
/// then `_sort_factors(factors, multiple=True)`.
fn collect_factors(o: &Obj) -> Obj {
    let int = |o: &Obj| match o {
        Obj::Int(n) => n.clone(),
        _ => not_ported("_collect_factors of these factors"),
    };
    let list = |o: &Obj| items(o).unwrap_or_else(|| type_error("expected a list"));
    let mut found: Vec<(Vec<Int>, Int)> = vec![];
    for pair in list(o) {
        let pair = list(&pair);
        let [f, n] = pair.as_slice() else {
            raise(ErrorKind::ValueError, "expected two values to unpack")
        };
        let (f, n): (Vec<Int>, Int) = (list(f).iter().map(int).collect(), int(n));
        match found.iter_mut().find(|(g, _)| *g == f) {
            Some((_, m)) => *m = &*m + &n,
            None => found.push((f, n)),
        }
    }
    found.in_order_by(|(f, m), (g, n)| (f.len(), m, f).cmp(&(g.len(), n, g)));
    let of = |(f, n): (Vec<Int>, Int)| {
        let f = Obj::list(f.into_iter().map(Obj::Int).collect());
        Obj::tuple(vec![f, Obj::Int(n)])
    };
    Obj::list(found.into_iter().map(of).collect())
}

fn functions(name: &str, mut args: Args) -> Result<Obj, Args> {
    let required = |o: Option<Obj>| o.expect("required");
    if let Some(name) = name.strip_prefix("dense.") {
        return dense(name, args);
    }
    Ok(match name {
        "domainmatrix.DomainMatrix" => {
            let fmt = args.take("fmt");
            let [rows, shape, k] = args.bind(["rows", "shape", "domain"], 3);
            let (rows, shape) = (required(rows), required(shape));
            let m = match &rows {
                Obj::List(_) => new_dense(&rows, &shape, &domain_of(&required(k))),
                o if is_dict(o) => new_sparse(&rows, &shape, &domain_of(&required(k))),
                _ => type_error("Input should be list-of-lists or dict-of-dicts"),
            };
            match fmt_of(fmt) {
                Some(f) => wrap(m.to_fmt(f)),
                None => wrap(m),
            }
        }
        "domainmatrix.DM" => {
            let [rows, k] = args.bind(["rows", "domain"], 2);
            wrap(from_list(&required(rows), &domain_of(&required(k))))
        }
        "ddm.DDM" => {
            let [rows, shape, k] = args.bind(["rowslist", "shape", "domain"], 3);
            wrap_rep(new_dense(
                &required(rows),
                &required(shape),
                &domain_of(&required(k)),
            ))
        }
        "dfm.DFM_dummy" => raise(
            ErrorKind::NotImplementedError,
            "DFM requires GROUND_TYPES=flint.",
        ),
        "domainmatrix._collect_factors" => {
            let [v] = args.bind(["factors_list"], 1);
            collect_factors(&required(v))
        }
        "linsolve._lin_eq2dict" => {
            let [a, symbols] = args.bind(["a", "symset"], 2);
            let (a, symbols) = (sympify_expr(&required(a)), exprs(&required(symbols)));
            linear_parts(crate::linear::lin_eq2dict(&a, &symbols))
        }
        "linsolve._linear_eq_to_dict" => {
            let [eqs, symbols] = args.bind(["eqs", "syms"], 2);
            let (eqs, symbols) = (exprs(&required(eqs)), exprs(&required(symbols)));
            let (coeffs, terms) = eqs
                .iter()
                .map(|e| {
                    let Obj::Tuple(t) = linear_parts(crate::linear::eq_to_dict(e, &symbols)) else {
                        unreachable!("a pair")
                    };
                    (t[0].clone(), t[1].clone())
                })
                .unzip();
            Obj::tuple(vec![Obj::list(terms), Obj::list(coeffs)])
        }
        "sdm.SDM" => {
            let [rows, shape, k] = args.bind(["elemsdict", "shape", "domain"], 3);
            wrap_rep(new_sparse(
                &required(rows),
                &required(shape),
                &domain_of(&required(k)),
            ))
        }
        "domainscalar.DomainScalar" => {
            let [e, k] = args.bind(["element", "domain"], 2);
            let (e, k) = (required(e), required(k));
            let Obj::Domain(k) = &k else {
                type_error("domain should be of type Domain")
            };
            let of_type = match &e {
                Obj::Expr(_) => k.is_exraw(),
                e => own_domain(e).is_some_and(|(k0, _)| k0 == *k),
            };
            if !of_type {
                type_error("the element should be in the domain");
            }
            wrap_scalar(element(k, &e), k)
        }
        "sdm.sdm_irref" => {
            let [a] = args.bind(["A"], 1);
            let (a, k) = sparse_map(&required(a), None);
            let (r, pivots, columns) = sdm::irref(&a, &k);
            let columns = columns.iter().map(|(c, s)| {
                let s: Vec<usize> = s.iter().copied().collect();
                (int(*c), eval::new_set(ints(&s)))
            });
            Obj::tuple(vec![
                map_obj(&k, &r),
                Obj::list(ints(&pivots)),
                dict(columns.collect()),
            ])
        }
        "sdm.sdm_rref_den" => {
            let [a, k] = args.bind(["A", "K"], 2);
            let k = domain_of(&required(k));
            let (a, _) = sparse_map(&required(a), Some(&k));
            let (r, den, pivots) = sdm::rref_den(&a, &k);
            Obj::tuple(vec![
                map_obj(&k, &r),
                elem(&k, den),
                Obj::list(ints(&pivots)),
            ])
        }
        "sdm.sdm_berk" => {
            let [m, n, k] = args.bind(["M", "n", "K"], 3);
            let k = domain_of(&required(k));
            let (m, _) = sparse_map(&required(m), Some(&k));
            let p = sdm::berk(&m, size(&required(n)), &k);
            dict(
                p.iter()
                    .map(|(i, e)| (int(*i), elem(&k, e.clone())))
                    .collect(),
            )
        }
        "lll.ddm_lll" | "lll.ddm_lll_transform" | "lll._ddm_lll" => {
            let transform =
                name == "lll.ddm_lll_transform" || flag(args.take("return_transform"), false);
            let [x, delta] = args.bind(["x", "delta"], 1);
            let x = required(x);
            let Some(m) = as_matrix(&x).filter(|m| m.raw()).map(MatrixObj::get) else {
                not_ported("LLL of another object")
            };
            let (y, t) = lll::reduce(&m.to_ddm(), &delta_of(delta), transform);
            if name == "lll.ddm_lll" {
                return Ok(wrap_rep(y.into()));
            }
            let t = t.map_or(Obj::None, |t| wrap_rep(t.into()));
            Obj::tuple(vec![wrap_rep(y.into()), t])
        }
        "normalforms.smith_normal_form" => {
            let [m] = args.bind(["m"], 1);
            wrap(normalforms::smith_normal_form(&need(m)))
        }
        "normalforms.is_smith_normal_form" => {
            let [m] = args.bind(["m"], 1);
            Obj::Bool(normalforms::is_smith_normal_form(&need(m)))
        }
        "normalforms.smith_normal_decomp" => {
            let [m] = args.bind(["m"], 1);
            let v = normalforms::smith_normal_decomp(&need(m));
            Obj::tuple(v.into_iter().map(wrap).collect())
        }
        "normalforms.invariant_factors" => {
            let [m] = args.bind(["m"], 1);
            let m = need(m);
            let v = normalforms::invariant_factors(&m);
            Obj::tuple(v.into_iter().map(|e| elem(m.domain(), e)).collect())
        }
        "normalforms.hermite_normal_form" => {
            let d = args.take("D");
            let check = flag(args.take("check_rank"), false);
            let [a] = args.bind(["A"], 1);
            let a = need(a);
            match given(d) {
                None => wrap(normalforms::hermite_normal_form(&a, None, check)),
                Some(Obj::Int(d)) => wrap(normalforms::hermite_normal_form(&a, Some(&d), check)),
                Some(_) if !check => modulus_of_another_type(&a),
                Some(_) => not_ported("hermite_normal_form with this modulus"),
            }
        }
        "normalforms._hermite_normal_form" => {
            let [a] = args.bind(["A"], 1);
            wrap(normalforms::hermite(&need(a)))
        }
        "normalforms._hermite_normal_form_modulo_D" => {
            let [a, d] = args.bind(["A", "D"], 2);
            let a = need(a);
            match required(d) {
                Obj::Int(d) => wrap(normalforms::hermite_modulo(&a, &d)),
                _ => modulus_of_another_type(&a),
            }
        }
        "eigen.dom_eigenvects_to_sympy" => {
            let names = ["rational_eigenvects", "algebraic_eigenvects", "Matrix"];
            let options = args
                .kw
                .extract_if(.., |(k, _)| !names.contains(&k.as_str()));
            let options = options.collect();
            let [r, a, m] = args.bind(names, 3);
            eigen_to_sympy(&required(r), &required(a), &required(m), options)
        }
        "eigen.dom_eigenvects" => {
            let [a, l] = args.bind(["A", "l"], 1);
            eigen_obj(&eigen_matrix(&required(a)), l)
        }
        _ => return Err(args),
    })
}

/// `dom_eigenvects_to_sympy(rational, algebraic, Matrix, **options)`; the
/// options are those of `roots`.
fn eigen_to_sympy(
    rational: &Obj,
    algebraic: &Obj,
    matrix: &Obj,
    options: Vec<(String, Obj)>,
) -> Obj {
    let parts = |o: &Obj| {
        items(o)
            .and_then(|v| <[Obj; 4]>::try_from(v).ok())
            .unwrap_or_else(|| type_error("expected an eigenvalue"))
    };
    let column = |v: &mut dyn Iterator<Item = Expr>| {
        let v = Obj::list(v.map(Obj::Expr).collect());
        dispatch::call(matrix, vec![v], vec![])
    };
    let mut result = vec![];
    for o in dispatch::iterate(rational) {
        let [k, value, multiplicity, vectors] = parts(&o);
        let k = domain_of(&k);
        let value = Obj::Expr(to_sympy(&k, &element(&k, &value)));
        let vectors = need(Some(vectors)).to_list();
        let vector = |v: &Vec<El>| column(&mut v.iter().map(|e| to_sympy(&k, e)));
        let vectors = Obj::list(vectors.iter().map(vector).collect());
        result.push(Obj::tuple(vec![value, multiplicity, vectors]));
    }
    for o in dispatch::iterate(algebraic) {
        let [k, minpoly, multiplicity, vectors] = parts(&o);
        let k = domain_of(&k);
        let minpoly = sympify_expr(&minpoly);
        let Some(p) = Poly::of(&minpoly) else {
            not_ported("a minimal polynomial that is no Poly")
        };
        let l = &p.gens[0];
        let vectors = need(Some(vectors)).to_list();
        let vectors: Vec<Vec<Expr>> = vectors
            .iter()
            .map(|v| v.iter().map(|e| to_sympy(&k, e)).collect())
            .collect();
        let f = p.as_expr();
        let call = |name: &str, args: Vec<Obj>, options| {
            dispatch::call(&dispatch::object(name, false), args, options)
        };
        let args = vec![Obj::Expr(f.clone()), Obj::Expr(l.clone())];
        let mut values = dispatch::iterate(&call(
            "sympy.polys.polyroots.roots",
            args.clone(),
            options.clone(),
        ));
        let degree = p.degree(0).unwrap_or(0);
        if values.len() as i64 != degree {
            let root = |i| {
                let args = args.iter().cloned().chain([Obj::Int(i)]).collect();
                call("sympy.polys.rootoftools.ComplexRootOf", args, vec![])
            };
            values = (0..degree).map(|i| root(i.into())).collect();
        }
        for value in values {
            let e = sympify_expr(&value);
            let vector = |v: &Vec<Expr>| column(&mut v.iter().map(|x| x.subs(l, &e)));
            let vectors = Obj::list(vectors.iter().map(vector).collect());
            result.push(Obj::tuple(vec![value, multiplicity.clone(), vectors]));
        }
    }
    Obj::list(result)
}

fn modulus_of_another_type(a: &DomainMatrix) -> ! {
    let message = if a.domain().is_zz() {
        "Modulus D must be positive element of domain ZZ."
    } else {
        "Matrix must be over domain ZZ."
    };
    raise(ErrorKind::DMDomainError, message)
}

fn call(target: &str, args: Args) -> Result<Obj, Args> {
    match target.strip_prefix(PACKAGE) {
        Some(name) => functions(name, args),
        None => Err(args),
    }
}

/// Methods of the classes themselves; `DDM.method(m, ...)` is
/// `m.method(...)`.
fn method(o: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    let Obj::Entry(e) = o else { return Err(args) };
    if e.target == "sympy.polys.matrices.dfm.DFM_dummy" {
        return Ok(match name {
            // (SymPy without python-flint)
            "_supports_domain" => Obj::Bool(false),
            _ => raise(ErrorKind::NotImplementedError, ""),
        });
    }
    if !matches!(e.target, DOMAIN_MATRIX | DDM | SDM | DOMAIN_SCALAR) {
        return Err(args);
    }
    args = match class_method(e.target, name, args) {
        Err(args) => args,
        done => return done,
    };
    match args.pos.first() {
        Some(Obj::Py(p)) if p.class() == e.target => {
            let Obj::Py(p) = args.pos.remove(0) else {
                unreachable!("just looked at")
            };
            Ok(p.method(name, args))
        }
        _ => not_ported(format!("{}.{name}", e.target)),
    }
}

/// `class.name`: a method of the class, taken before it is called.
fn attribute(o: &Obj, name: &str) -> Option<Obj> {
    let Obj::Entry(e) = o else { return None };
    let ours = matches!(e.target, DOMAIN_MATRIX | DDM | SDM | DOMAIN_SCALAR);
    (ours && !name.starts_with("__")).then(|| Obj::Method(Rc::new((o.clone(), name.to_string()))))
}

/// How the evaluator reaches the above. (The methods of the objects go
/// through [`super::ext`].)
pub(super) const AREA: Area = Area {
    call,
    method,
    attribute,
    binop,
    unary,
    ..Area::NONE
};
