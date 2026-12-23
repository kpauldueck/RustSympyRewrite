//! Names of `sympy.integrals.rde` and `sympy.integrals.prde`, and
//! `sympy.polys.polymatrix`, whose matrices the parametric functions use.

use std::rc::Rc;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::integrals::prde::{self, PolyMatrix};
use crate::integrals::rde::{self, Frac, Num, Solution};
use crate::integrals::risch::DifferentialExtension;
use crate::parsing::ast::Kind;
use crate::parsing::dispatch::iterate;
use crate::parsing::eval::{Args, slice_places, sympify_expr, type_error};
use crate::parsing::instance::Instance;
use crate::parsing::pyobj::Obj;

use crate::polys::poly::Poly;

use rsympy_poly::{Dom, El, PolyElem};

use super::Method;

pub(super) const METHODS: &[Method] = &[];

pub(super) fn call_method(_e: &Expr, _name: &str, _args: Args) -> Obj {
    unreachable!("not in METHODS")
}

pub(super) fn attribute(_e: &Expr, _name: &str) -> Option<Obj> {
    None
}

// ---------------------------------------------------------------------------
// arguments and results

/// A call's arguments, by position.
struct Given([Option<Obj>; 8]);

impl Given {
    /// Binds `names`; those after the first `required` are optional.
    fn new(args: &mut Args, names: &[&str], required: usize) -> Given {
        let mut all = [""; 8];
        all[..names.len()].copy_from_slice(names);
        if args.pos.len() > names.len() {
            type_error(format!("{}() takes fewer arguments", args.name));
        }
        Given(args.bind(all, required))
    }

    fn get(&self, i: usize) -> &Obj {
        self.0[i].as_ref().expect("a required argument")
    }

    fn poly(&self, i: usize) -> Poly {
        poly(self.get(i))
    }

    fn polys(&self, i: usize) -> Vec<Poly> {
        iterate(self.get(i)).iter().map(poly).collect()
    }

    fn frac(&self, i: usize) -> Frac {
        (self.poly(i), self.poly(i + 1))
    }

    fn fracs(&self, i: usize) -> Vec<Frac> {
        let pair = |o: &Obj| match iterate(o).as_slice() {
            [a, d] => (poly(a), poly(d)),
            _ => raise(ErrorKind::ValueError, "too many values to unpack"),
        };
        iterate(self.get(i)).iter().map(pair).collect()
    }

    fn num(&self, i: usize) -> Num {
        match self.get(i) {
            Obj::Int(n) => match n.as_i64() {
                Some(n) => Num::Int(n),
                None => not_ported("a degree of this size"),
            },
            o => Num::Expr(sympify_expr(o)),
        }
    }

    fn int(&self, i: usize) -> i64 {
        match self.num(i) {
            Num::Int(n) => n,
            Num::Expr(e) => match e.as_int().and_then(|n| n.as_i64()) {
                Some(n) => n,
                None => not_ported("a bound that is no integer"),
            },
        }
    }

    fn expr(&self, i: usize) -> Expr {
        sympify_expr(self.get(i))
    }

    fn de(&self, i: usize) -> DifferentialExtension {
        extension(self.get(i))
    }

    fn matrix(&self, i: usize) -> Rc<PolyMatrix> {
        matrix_of(self.get(i)).unwrap_or_else(|| not_ported("a matrix that is no PolyMatrix"))
    }

    /// An optional argument that is not `None`.
    fn given(&self, i: usize) -> Option<&Obj> {
        self.0[i].as_ref().filter(|o| !matches!(o, Obj::None))
    }

    /// `case='auto'`, where `None` stands for `'auto'`.
    fn case(&self, i: usize) -> Option<String> {
        match &self.0[i] {
            None => None,
            Some(Obj::Str(s)) if &**s == "auto" => None,
            Some(Obj::Str(s)) => Some(s.to_string()),
            Some(_) => not_ported("a case that is no string"),
        }
    }

    fn flag(&self, i: usize, default: bool) -> bool {
        self.0[i].as_ref().map_or(default, Obj::truthy)
    }
}

fn poly(o: &Obj) -> Poly {
    match o {
        Obj::Expr(e) if let Some(p) = Poly::of(e) => p.clone(),
        _ => not_ported("an argument that is no Poly"),
    }
}

fn expr(e: Expr) -> Obj {
    Obj::Expr(e)
}

fn p(p: Poly) -> Obj {
    Obj::Expr(p.expr())
}

fn f((a, d): Frac) -> Obj {
    Obj::tuple(vec![p(a), p(d)])
}

fn ps(v: Vec<Poly>) -> Obj {
    Obj::list(v.into_iter().map(p).collect())
}

fn fs(v: Vec<Frac>) -> Obj {
    Obj::list(v.into_iter().map(f).collect())
}

fn int(n: i64) -> Obj {
    Obj::Int(n.into())
}

fn num(n: Num) -> Obj {
    match n {
        Num::Int(n) => int(n),
        Num::Expr(e) => expr(e),
    }
}

/// An order; `oo` for `None`.
fn order(n: Option<i64>) -> Obj {
    n.map_or_else(|| expr(crate::numbers::s::infinity()), int)
}

fn solution(r: Solution) -> Obj {
    let or_none = |q: Option<Poly>| q.map_or(Obj::None, p);
    match r {
        Solution::Poly(q) => p(q),
        Solution::Below(h, b, c) => Obj::tuple(vec![p(h), or_none(b), or_none(c)]),
        Solution::Equal(h, m, c) => Obj::tuple(vec![p(h), num(m), p(c)]),
    }
}

fn pairs(v: Vec<(Expr, Expr)>) -> Obj {
    let pair = |(a, b)| Obj::tuple(vec![expr(a), expr(b)]);
    Obj::list(v.into_iter().map(pair).collect())
}

fn exprs(v: impl IntoIterator<Item = Expr>) -> Obj {
    Obj::tuple(v.into_iter().map(expr).collect())
}

fn option<T>(v: Option<T>, f: impl FnOnce(T) -> Obj) -> Obj {
    v.map_or(Obj::None, f)
}

/// The `DifferentialExtension` that an object is.
fn extension(o: &Obj) -> DifferentialExtension {
    let Obj::Inst(i) = o else {
        not_ported("an argument that is no DifferentialExtension");
    };
    if !i.is("sympy.integrals.risch.DifferentialExtension") {
        not_ported("an argument that is no DifferentialExtension");
    }
    let all = |name: &str| match i.get(name) {
        Obj::None => None,
        o => Some(iterate(&o)),
    };
    let opt = |o: &Obj| (!matches!(o, Obj::None)).then(|| sympify_expr(o));
    let mut de =
        DifferentialExtension::blank(all("D").unwrap_or_default().iter().map(poly).collect());
    de.T = all("T")
        .unwrap_or_default()
        .iter()
        .map(sympify_expr)
        .collect();
    de.x = sympify_expr(&i.get("x"));
    de.exts = all("exts").map(|v| {
        v.iter()
            .map(|o| match o {
                Obj::Str(s) => Some(s.to_string()),
                _ => None,
            })
            .collect()
    });
    de.extargs = all("extargs").map(|v| v.iter().map(opt).collect());
    let de = DifferentialExtension::from_extension(de);
    let Obj::Int(level) = i.get("level") else {
        not_ported("a level that is no int");
    };
    while Some(de.level()) != level.as_i64() {
        de.decrement_level();
    }
    de
}

// ---------------------------------------------------------------------------
// matrices

const MATRIX: &str = "sympy.polys.polymatrix.MutablePolyDenseMatrix";

/// The matrix that an object is.
fn matrix_of(o: &Obj) -> Option<Rc<PolyMatrix>> {
    let Obj::Inst(i) = o else { return None };
    i.is(MATRIX).then(|| {
        i.cached(|| {
            let Obj::Inst(dm) = i.get("_dm") else {
                not_ported("a PolyMatrix without its DomainMatrix");
            };
            let Obj::Domain(ring) = dm.get("domain") else {
                not_ported("a DomainMatrix without a domain");
            };
            let place = |o: &Obj| match o {
                Obj::Int(i) => i.as_usize().expect("an index"),
                _ => not_ported("an index that is no int"),
            };
            let shape: Vec<usize> = iterate(&dm.get("shape")).iter().map(place).collect();
            let Obj::Dict(rows) = dm.base() else {
                not_ported("a DomainMatrix that is not sparse");
            };
            let mut data = vec![std::collections::BTreeMap::new(); shape[0]];
            for (r, row) in rows.borrow().iter() {
                let Obj::Dict(row) = row else {
                    not_ported("a row that is no dict");
                };
                for (c, e) in row.borrow().iter() {
                    match e {
                        Obj::Elem(e) if let El::Poly(e) = &e.1 => {
                            data[place(r)].insert(place(c), (**e).clone());
                        }
                        _ => not_ported("an item that is no PolyElement"),
                    }
                }
            }
            PolyMatrix::from_rows(shape[1], &ring, data)
        })
    })
}

fn matrix(m: PolyMatrix) -> Obj {
    let dict = |v: Vec<(Obj, Obj)>| Obj::Dict(Rc::new(v.into()));
    let ring = m.ring();
    let index = |i: usize| int(i as i64);
    let rows = (m.row_maps().iter().enumerate())
        .filter(|(_, row)| !row.is_empty())
        .map(|(i, row)| {
            let item =
                |e: &PolyElem| Obj::Elem(Rc::new((ring.clone(), El::Poly(e.clone().into()))));
            let row = row.iter().map(|(j, e)| (index(*j), item(e))).collect();
            (index(i), dict(row))
        })
        .collect();
    let shape = Obj::tuple(vec![index(m.rows), index(m.cols)]);
    let dm = Instance::new(
        crate::parsing::instance::DOMAIN_MATRIX,
        dict(rows),
        vec![("shape", shape), ("domain", Obj::Domain(ring.clone()))],
    );
    let i = Instance::new(
        MATRIX,
        Obj::None,
        vec![
            ("_dm", Obj::Inst(dm)),
            ("ring", Obj::Domain(ring)),
            ("domain", Obj::Domain(m.domain().clone())),
            ("gens", exprs(m.gens())),
        ],
    );
    i.cached(|| m);
    Obj::Inst(i)
}

fn matrices(v: Vec<PolyMatrix>) -> Obj {
    Obj::list(v.into_iter().map(matrix).collect())
}

/// `PolyMatrix(*args, ring=ring)`.
fn new_matrix(args: &mut Args) -> PolyMatrix {
    let ring = args.take("ring").filter(|r| !matches!(r, Obj::None));
    args.no_more_keywords();
    let sizes = |o: &Obj| match o {
        Obj::Int(i) => i.as_usize(),
        _ => None,
    };
    let (rows, cols, items, gens): (usize, usize, Vec<Obj>, &[Obj]) = match args.pos.as_slice() {
        [] => {
            if ring.is_none() {
                type_error("The ring needs to be specified for an empty PolyMatrix");
            }
            (0, 0, vec![], &[])
        }
        [Obj::List(v), gens @ ..] => {
            let v = v.borrow();
            match v.first() {
                None => (0, 0, vec![], gens),
                Some(Obj::List(_) | Obj::Tuple(_)) => {
                    let rows: Vec<Vec<Obj>> = v.iter().map(iterate).collect();
                    let cols = rows[0].len();
                    if rows.iter().any(|r| r.len() != cols) {
                        not_ported("PolyMatrix with rows of different lengths");
                    }
                    (rows.len(), cols, rows.concat(), gens)
                }
                Some(_) => (v.len(), 1, v.clone(), gens),
            }
        }
        [r, c, Obj::List(v), gens @ ..] if let (Some(r), Some(c)) = (sizes(r), sizes(c)) => {
            let v = v.borrow().clone();
            if v.len() != r * c {
                not_ported("PolyMatrix with a list of another length");
            }
            (r, c, v, gens)
        }
        [Obj::Int(_), Obj::Int(_), Obj::Lambda(_), ..] => not_ported("PolyMatrix of a function"),
        _ => type_error("Invalid arguments"),
    };
    let gens = match gens {
        [Obj::Tuple(t)] => t.to_vec(),
        g => g.to_vec(),
    };
    let items: Vec<Expr> = items.iter().map(sympify_expr).collect();
    let gens: Vec<Expr> = gens.iter().map(sympify_expr).collect();
    match ring {
        None => PolyMatrix::new(rows, cols, &items, &gens),
        Some(Obj::Domain(ring @ Dom::Poly(_))) => PolyMatrix::in_ring(rows, cols, &items, &ring),
        Some(_) => not_ported("PolyMatrix with a ring of this kind"),
    }
}

/// `m.name(*args)`.
pub(super) fn object_method(o: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(m) = matrix_of(o) else {
        return Err(args);
    };
    let joined = |args: &mut Args, join: fn(&PolyMatrix, &PolyMatrix) -> PolyMatrix| {
        let a = Given::new(args, &["other"], 1);
        matrix(join(&m, &a.matrix(0)))
    };
    Ok(match name {
        "nullspace" => {
            Given::new(&mut args, &[], 0);
            matrices(m.nullspace())
        }
        "rank" => {
            Given::new(&mut args, &[], 0);
            int(m.rank() as i64)
        }
        "rref" => {
            Given::new(&mut args, &["simplify", "normalize_last"], 0);
            let (r, pivots) = m.rref();
            let pivots = pivots.into_iter().map(|i| int(i as i64)).collect();
            Obj::tuple(vec![matrix(r), Obj::tuple(pivots)])
        }
        "row_join" => joined(&mut args, PolyMatrix::row_join),
        "col_join" => joined(&mut args, PolyMatrix::col_join),
        "set_gens" => {
            let a = Given::new(&mut args, &["gens"], 1);
            matrix(m.set_gens(&a.expr(0)))
        }
        "__len__" => int(m.len() as i64),
        _ => not_ported(format!("PolyMatrix.{name}")),
    })
}

pub(super) fn object_attribute(o: &Obj, name: &str) -> Option<Obj> {
    let m = matrix_of(o)?;
    let index = |i: usize| int(i as i64);
    match name {
        "rows" => Some(index(m.rows)),
        "cols" => Some(index(m.cols)),
        "shape" => Some(Obj::tuple(vec![index(m.rows), index(m.cols)])),
        _ => None,
    }
}

/// `a == b`. (The shapes of the sparse matrices are not compared.)
pub(super) fn object_eq(a: &Obj, b: &Obj) -> Option<bool> {
    match (matrix_of(a), matrix_of(b)) {
        (None, None) => None,
        (Some(a), Some(b)) => {
            let rows = |m: &PolyMatrix| -> Vec<_> {
                let all = m.row_maps().iter().cloned().enumerate();
                all.filter(|(_, r)| !r.is_empty()).collect()
            };
            Some(a.ring() == b.ring() && rows(&a) == rows(&b))
        }
        _ => Some(false),
    }
}

pub(super) fn object_binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    let (m, n) = (matrix_of(a), matrix_of(b));
    if m.is_none() && n.is_none() {
        return None;
    }
    let r = match (op, m, n) {
        (Kind::Add, Some(a), Some(b)) => a.add(&b),
        (Kind::Sub, Some(a), Some(b)) => a.sub(&b),
        (Kind::Mult, Some(a), Some(b)) => a.mul(&b),
        (Kind::Mult, Some(a), None) if matches!(b, Obj::Int(_) | Obj::Expr(_)) => {
            a.mul_expr(&sympify_expr(b))
        }
        (Kind::Div, Some(a), None) if matches!(b, Obj::Int(_) | Obj::Expr(_)) => {
            a.truediv(&sympify_expr(b))
        }
        _ => not_ported(format!("{op:?} of a PolyMatrix with this object")),
    };
    Some(matrix(r))
}

pub(super) fn object_unary(op: Kind, a: &Obj) -> Option<Obj> {
    let m = matrix_of(a)?;
    match op {
        Kind::USub => Some(matrix(m.neg())),
        _ => None,
    }
}

pub(super) fn object_subscript(o: &Obj, key: &Obj) -> Option<Obj> {
    let m = matrix_of(o)?;
    // a contiguous range of places
    let range = |s: &(Obj, Obj, Obj), len: usize| {
        let places: Vec<usize> = slice_places(s, len).collect();
        let start = places.first().copied().unwrap_or(0);
        if places.iter().enumerate().any(|(i, k)| *k != start + i) {
            not_ported("a PolyMatrix with a slice that has a step");
        }
        start..start + places.len()
    };
    let place = |i: i64, len: usize| {
        let i = if i < 0 { i + len as i64 } else { i };
        usize::try_from(i)
            .ok()
            .filter(|i| *i < len)
            .unwrap_or_else(|| raise(ErrorKind::IndexError, "index out of range"))
    };
    let small = |i: &rsympy_num::Int| i.as_i64().unwrap_or_else(|| not_ported("this index"));
    Some(match key {
        Obj::Int(k) => {
            if m.cols == 0 {
                raise(ErrorKind::ZeroDivisionError, "integer modulo by zero");
            }
            let (k, cols) = (small(k), m.cols as i64);
            p(m.get(
                place(k.div_euclid(cols), m.rows),
                k.rem_euclid(cols) as usize,
            ))
        }
        Obj::Slice(s) => {
            let all = m.flat();
            ps(slice_places(s, all.len()).map(|k| all[k].clone()).collect())
        }
        Obj::Tuple(t) => match t.as_slice() {
            [Obj::Int(i), Obj::Int(j)] => {
                p(m.get(place(small(i), m.rows), place(small(j), m.cols)))
            }
            [Obj::Slice(i), Obj::Slice(j)] => matrix(m.block(range(i, m.rows), range(j, m.cols))),
            _ => not_ported("a PolyMatrix with this index"),
        },
        _ => not_ported("a PolyMatrix with this index"),
    })
}

// ---------------------------------------------------------------------------
// functions

pub(super) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    if target == MATRIX {
        return Ok(matrix(new_matrix(&mut args)));
    }
    if let Some(name) = target.strip_prefix("sympy.integrals.rde.") {
        return rde_function(name, args);
    }
    if let Some(name) = target.strip_prefix("sympy.integrals.prde.") {
        return prde_function(name, args);
    }
    Err(args)
}

fn rde_function(name: &str, mut args: Args) -> Result<Obj, Args> {
    let args = &mut args;
    // (b, c, n, DE)
    let equation = |args: &mut Args| {
        let a = Given::new(args, &["b", "c", "n", "DE"], 4);
        (a.poly(0), a.poly(1), a.num(2), a.de(3))
    };
    let at_poly = |args: &mut Args, f: fn(&Poly, &Poly, &Num, &DifferentialExtension) -> Poly| {
        let (b, c, n, de) = equation(args);
        p(f(&b, &c, &n, &de))
    };
    Ok(match name {
        "order_at" => {
            let a = Given::new(args, &["a", "p", "t"], 3);
            order(rde::order_at(&a.poly(0), &a.poly(1), &a.expr(2)))
        }
        "order_at_oo" => {
            let a = Given::new(args, &["a", "d", "t"], 3);
            order(rde::order_at_oo(&a.poly(0), &a.poly(1), &a.expr(2)))
        }
        "weak_normalizer" => {
            let a = Given::new(args, &["a", "d", "DE", "z"], 3);
            let z = a.given(3).map(sympify_expr);
            let (q, r) = rde::weak_normalizer(&a.poly(0), &a.poly(1), &a.de(2), z.as_ref());
            Obj::tuple(vec![p(q), f(r)])
        }
        "normal_denom" => {
            let a = Given::new(args, &["fa", "fd", "ga", "gd", "DE"], 5);
            let ((fa, fd), (ga, gd)) = (a.frac(0), a.frac(2));
            let (a, b, c, h) = rde::normal_denom(&fa, &fd, &ga, &gd, &a.de(4));
            Obj::tuple(vec![p(a), f(b), f(c), p(h)])
        }
        "special_denom" => {
            let names = ["a", "ba", "bd", "ca", "cd", "DE", "case"];
            let a = Given::new(args, &names, 6);
            let ((ba, bd), (ca, cd)) = (a.frac(1), a.frac(3));
            let case = a.case(6);
            let (a, b, c, h) =
                rde::special_denom(&a.poly(0), &ba, &bd, &ca, &cd, &a.de(5), case.as_deref());
            Obj::tuple(vec![p(a), p(b), p(c), p(h)])
        }
        "bound_degree" => {
            let a = Given::new(args, &["a", "b", "cQ", "DE", "case", "parametric"], 4);
            let cq = if a.flag(5, false) {
                a.polys(2)
            } else {
                vec![a.poly(2)]
            };
            let case = a.case(4);
            num(rde::bound_degree(
                &a.poly(0),
                &a.poly(1),
                &cq,
                &a.de(3),
                case.as_deref(),
            ))
        }
        "spde" => {
            let a = Given::new(args, &["a", "b", "c", "n", "DE"], 5);
            let (b, c, m, alpha, beta) =
                rde::spde(&a.poly(0), &a.poly(1), &a.poly(2), &a.num(3), &a.de(4));
            Obj::tuple(vec![p(b), p(c), num(m), p(alpha), p(beta)])
        }
        "no_cancel_b_large" => at_poly(args, rde::no_cancel_b_large),
        "cancel_primitive" => at_poly(args, rde::cancel_primitive),
        "cancel_exp" => at_poly(args, rde::cancel_exp),
        "no_cancel_b_small" => {
            let (b, c, n, de) = equation(args);
            solution(rde::no_cancel_b_small(&b, &c, &n, &de))
        }
        "no_cancel_equal" => {
            let (b, c, n, de) = equation(args);
            solution(rde::no_cancel_equal(&b, &c, &n, &de))
        }
        "solve_poly_rde" => {
            let a = Given::new(args, &["b", "cQ", "n", "DE", "parametric"], 4);
            if a.flag(4, false) {
                let (h, m) = rde::solve_poly_prde(&a.poly(0), &a.polys(1), &a.num(2), &a.de(3));
                Obj::tuple(vec![ps(h), matrix(m)])
            } else {
                p(rde::solve_poly_rde(
                    &a.poly(0),
                    &a.poly(1),
                    &a.num(2),
                    &a.de(3),
                ))
            }
        }
        "rischDE" => {
            let a = Given::new(args, &["fa", "fd", "ga", "gd", "DE"], 5);
            let ((fa, fd), (ga, gd)) = (a.frac(0), a.frac(2));
            f(rde::risch_de(&fa, &fd, &ga, &gd, &a.de(4)))
        }
        _ => not_ported(name),
    })
}

fn prde_function(name: &str, mut args: Args) -> Result<Obj, Args> {
    let args = &mut args;
    // (b, Q, n, DE)
    type Direct = fn(&Poly, &[Poly], i64, &DifferentialExtension) -> (Vec<Poly>, PolyMatrix);
    let direct = |args: &mut Args, f: Direct| {
        let a = Given::new(args, &["b", "Q", "n", "DE"], 4);
        let (h, m) = f(&a.poly(0), &a.polys(1), a.int(2), &a.de(3));
        Obj::tuple(vec![ps(h), matrix(m)])
    };
    let log_deriv = |r: Option<prde::LogDeriv>| option(r, |(n, m, v)| exprs([n, m, v]));
    Ok(match name {
        "prde_normal_denom" => {
            let a = Given::new(args, &["fa", "fd", "G", "DE"], 4);
            let (fa, fd) = a.frac(0);
            let (a, b, g, h) = prde::prde_normal_denom(&fa, &fd, &a.fracs(2), &a.de(3));
            Obj::tuple(vec![p(a), f(b), fs(g), p(h)])
        }
        "real_imag" => {
            let a = Given::new(args, &["ba", "bd", "gen"], 3);
            let (r, i, d) = prde::real_imag(&a.poly(0), &a.poly(1), &a.expr(2));
            Obj::tuple(vec![p(r), p(i), p(d)])
        }
        "prde_special_denom" => {
            let a = Given::new(args, &["a", "ba", "bd", "G", "DE", "case"], 5);
            let (ba, bd) = a.frac(1);
            let case = a.case(5);
            let (a, b, g, h) = prde::prde_special_denom(
                &a.poly(0),
                &ba,
                &bd,
                &a.fracs(3),
                &a.de(4),
                case.as_deref(),
            );
            Obj::tuple(vec![p(a), p(b), fs(g), p(h)])
        }
        "prde_linear_constraints" => {
            let a = Given::new(args, &["a", "b", "G", "DE"], 4);
            let (q, m) = prde::prde_linear_constraints(&a.fracs(2), &a.de(3));
            Obj::tuple(vec![Obj::tuple(q.into_iter().map(p).collect()), matrix(m)])
        }
        "poly_linear_constraints" => {
            let a = Given::new(args, &["p", "d"], 2);
            let (q, m) = prde::poly_linear_constraints(&a.polys(0), &a.poly(1));
            Obj::tuple(vec![Obj::tuple(q.into_iter().map(p).collect()), matrix(m)])
        }
        "constant_system" => {
            let a = Given::new(args, &["A", "u", "DE"], 3);
            let (b, v) = prde::constant_system(&a.matrix(0), &a.matrix(1), &a.de(2));
            Obj::tuple(vec![matrix(b), matrix(v)])
        }
        "prde_spde" => {
            let a = Given::new(args, &["a", "b", "Q", "n", "DE"], 5);
            let (a, b, q, r, n) =
                prde::prde_spde(&a.poly(0), &a.poly(1), &a.polys(2), &a.num(3), &a.de(4));
            Obj::tuple(vec![p(a), p(b), ps(q), ps(r), num(n)])
        }
        "prde_no_cancel_b_large" => direct(args, prde::prde_no_cancel_b_large),
        "prde_no_cancel_b_small" => direct(args, prde::prde_no_cancel_b_small),
        "prde_cancel_liouvillian" => direct(args, prde::prde_cancel_liouvillian),
        "param_poly_rischDE" => {
            let a = Given::new(args, &["a", "b", "q", "n", "DE"], 5);
            let (h, m) =
                prde::param_poly_risch_de(&a.poly(0), &a.poly(1), &a.polys(2), a.int(3), &a.de(4));
            Obj::tuple(vec![ps(h), matrix(m)])
        }
        "param_rischDE" => {
            let a = Given::new(args, &["fa", "fd", "G", "DE"], 4);
            let (fa, fd) = a.frac(0);
            let (h, m) = prde::param_risch_de(&fa, &fd, &a.fracs(2), &a.de(3));
            Obj::tuple(vec![fs(h), matrix(m)])
        }
        "limited_integrate_reduce" => {
            let a = Given::new(args, &["fa", "fd", "G", "DE"], 4);
            let (fa, fd) = a.frac(0);
            let (a, b, h, n, g, v) =
                prde::limited_integrate_reduce(&fa, &fd, &a.fracs(2), &a.de(3));
            Obj::tuple(vec![p(a), p(b), p(h), int(n), f(g), fs(v)])
        }
        "limited_integrate" => {
            let a = Given::new(args, &["fa", "fd", "G", "DE"], 4);
            let (fa, fd) = a.frac(0);
            let r = prde::limited_integrate(&fa, &fd, &a.fracs(2), &a.de(3));
            option(r, |(y, c)| Obj::tuple(vec![f(y), ps(c)]))
        }
        "parametric_log_deriv_heu" => {
            let a = Given::new(args, &["fa", "fd", "wa", "wd", "DE", "c1"], 5);
            let ((fa, fd), (wa, wd)) = (a.frac(0), a.frac(2));
            log_deriv(prde::parametric_log_deriv_heu(&fa, &fd, &wa, &wd, &a.de(4)))
        }
        "parametric_log_deriv" => {
            let a = Given::new(args, &["fa", "fd", "wa", "wd", "DE"], 5);
            let ((fa, fd), (wa, wd)) = (a.frac(0), a.frac(2));
            log_deriv(prde::parametric_log_deriv(&fa, &fd, &wa, &wd, &a.de(4)))
        }
        "is_deriv_k" => {
            let a = Given::new(args, &["fa", "fd", "DE"], 3);
            let (fa, fd) = a.frac(0);
            option(prde::is_deriv_k(&fa, &fd, &a.de(2)), |(ans, u, c)| {
                Obj::tuple(vec![pairs(ans), expr(u), expr(c)])
            })
        }
        "is_log_deriv_k_t_radical" => {
            let a = Given::new(args, &["fa", "fd", "DE", "Df"], 3);
            let (fa, fd) = a.frac(0);
            let r = prde::is_log_deriv_k_t_radical(&fa, &fd, &a.de(2), a.flag(3, true));
            option(r, |(ans, u, n, c)| {
                Obj::tuple(vec![pairs(ans), expr(u), expr(n), expr(c)])
            })
        }
        "is_log_deriv_k_t_radical_in_field" => {
            let a = Given::new(args, &["fa", "fd", "DE", "case", "z"], 3);
            let (fa, fd) = a.frac(0);
            let (case, z) = (a.case(3), a.given(4).map(sympify_expr));
            let r = prde::is_log_deriv_k_t_radical_in_field(
                &fa,
                &fd,
                &a.de(2),
                case.as_deref(),
                z.as_ref(),
            );
            option(r, |(n, u)| exprs([n, u]))
        }
        _ => not_ported(name),
    })
}
