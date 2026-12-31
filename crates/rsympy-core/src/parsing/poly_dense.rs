//! The dense layer by name: the functions of `densebasic`, `densearith`,
//! `densetools`, `euclidtools`, `sqfreetools`, `factortools` and
//! `galoistools` called on nested lists, and the same functions as
//! methods of a `PolyRing` (`compatibility.IPolys`), where polynomials are
//! elements of the ring.

use std::cell::RefCell;
use std::rc::Rc;
use std::sync::Arc;

use rsympy_num::Int;
use rsympy_poly::densebasic::NINF;
use rsympy_poly::{
    Dmp, Dom, El, PolyElem, PolyRing, densearith as da, densebasic as db, densetools as dt,
    euclidtools as et, factortools as ft, galoistools as gf, sqfreetools as sq,
};

use crate::error::{ErrorKind, not_ported, raise};
use crate::polys::options;

use super::eval::{Args, index, type_error, type_name};
use super::polyobj::{convert, elem, monom, monom_obj, own_domain, poly_elem};
use super::pyobj::Obj;
use super::routes_domains::items;

/// What a function gives.
enum Val {
    /// A polynomial like the arguments.
    P(Dmp),
    /// One without generator `.1`, or an element of the domain.
    Q(El, usize),
    /// A polynomial over the domain below.
    Below(Dmp),
    C(El),
    /// Nested lists, also for a ring.
    Nested(El),
    I(i64),
    N(Int),
    /// An Integer.
    S(Int),
    B(bool),
    None,
    /// A tuple of integers.
    M(Vec<i64>),
    T(Vec<Val>),
    L(Vec<Val>),
}

use Val::{B, Below, C, I, L, M, N, P, Q, S, T};

/// The arguments: of level `u` over `k`, in `ring` for its methods.
struct Src<'a> {
    k: Dom,
    u: usize,
    pos: &'a [Obj],
    /// Arguments behind the domain.
    extra: &'a [Obj],
    kw: &'a [(String, Obj)],
    ring: Option<&'a Arc<PolyRing>>,
    /// Whether the domain was given.
    domain: bool,
}

fn small(o: &Obj) -> i64 {
    index(o)
        .and_then(|i| i.as_i64())
        .unwrap_or_else(|| not_ported("this argument of a dense function"))
}

/// An argument that must be in the domain already.
fn ground(k: &Dom, o: &Obj) -> El {
    if k.is_exraw() {
        return convert(k, o);
    }
    match own_domain(o) {
        Some((k0, a)) if k0 == *k => a,
        _ if let Some(a) = super::anp::in_field(k, o) => a,
        _ => not_ported(format!("a {} in a dense polynomial", type_name(o))),
    }
}

pub(super) fn nested(k: &Dom, o: &Obj) -> El {
    match o {
        Obj::List(l) => El::List(l.borrow().iter().map(|o| nested(k, o)).collect()),
        o => ground(k, o),
    }
}

fn list(c: El) -> Dmp {
    match c {
        El::List(v) => v,
        _ => type_error("a dense polynomial expected"),
    }
}

impl Src<'_> {
    fn arg(&self, i: usize) -> &Obj {
        self.pos
            .get(i)
            .unwrap_or_else(|| type_error("missing a required positional argument"))
    }

    fn poly(&self, o: &Obj, u: usize) -> Dmp {
        let Some(r) = self.ring else {
            return list(nested(&self.k, o));
        };
        if matches!(o, Obj::List(_)) {
            return list(nested(&self.k, o));
        }
        let of = |p: &PolyElem| {
            let n = r.ngens();
            let own = p.ring == *r && u + 1 == n;
            let tail = u + 2 == n && p.ring.symbols[..] == r.symbols[1..];
            let head = u == 0 && p.ring.symbols[..] == r.symbols[..1];
            (own || (tail || head) && p.ring.domain == r.domain).then(|| p.to_dense())
        };
        match o {
            Obj::Elem(e) if let El::Poly(p) = &e.1 => {
                if let Some(f) = of(p) {
                    return f;
                }
                if u + 2 == r.ngens() && p.ring == *r {
                    // self.wrap(c).drop(0).to_dense()
                    let tail = r.drop_gen(0);
                    let mut q = tail.zero();
                    for (m, c) in p.d.iter() {
                        if m[0] != 0 {
                            not_ported("a polynomial that has the generator to drop");
                        }
                        q.d.insert(m[1..].to_vec(), c.clone());
                    }
                    return q.to_dense();
                }
                // IPolys.wrap
                raise(ErrorKind::NotImplementedError, "domain conversions")
            }
            o => {
                let c = convert(&self.k, o);
                if self.k.is_zero(&c) {
                    db::dmp_zero(u)
                } else {
                    db::dmp_ground(c, u)
                }
            }
        }
    }

    /// The lists of an argument, whatever they hold.
    fn shape(&self, i: usize) -> Dmp {
        fn walk(o: &Obj) -> El {
            match o {
                Obj::List(l) => El::List(l.borrow().iter().map(walk).collect()),
                _ => El::Int(Int::ONE),
            }
        }
        match self.ring {
            Some(_) => self.p(i),
            None => list(walk(self.arg(i))),
        }
    }

    fn p(&self, i: usize) -> Dmp {
        self.poly(self.arg(i), self.u)
    }

    /// A polynomial of one level less.
    fn q(&self, i: usize) -> El {
        if self.u == 0 {
            self.c(i)
        } else {
            El::List(self.poly(self.arg(i), self.u - 1))
        }
    }

    fn c(&self, i: usize) -> El {
        ground(&self.k, self.arg(i))
    }

    fn i(&self, i: usize) -> i64 {
        small(self.arg(i))
    }

    fn n(&self, i: usize) -> usize {
        usize::try_from(self.i(i)).unwrap_or_else(|_| not_ported("a negative index"))
    }

    fn list(&self, i: usize) -> Vec<Obj> {
        items(self.arg(i)).unwrap_or_else(|| not_ported("this argument of a dense function"))
    }

    fn ps(&self, i: usize) -> Vec<Dmp> {
        self.list(i).iter().map(|o| self.poly(o, self.u)).collect()
    }

    fn cs(&self, i: usize) -> Vec<El> {
        self.list(i).iter().map(|o| ground(&self.k, o)).collect()
    }

    fn int(&self, i: usize) -> Int {
        index(self.arg(i)).unwrap_or_else(|| not_ported("this argument of a dense function"))
    }

    fn flag(&self, name: &str, default: bool) -> bool {
        self.kw
            .iter()
            .find(|(k, _)| k == name)
            .map(|(_, v)| v)
            .or(self.extra.first())
            .map_or(default, Obj::truthy)
    }

    /// `f.name(*args)`'s result as an object.
    fn obj(&self, v: Val) -> Obj {
        let all = |v: Vec<Val>| v.into_iter().map(|v| self.obj(v)).collect();
        match v {
            P(f) => match self.ring {
                Some(r) => poly_elem(r.from_dense(&f)),
                None => self.plain(El::List(f)),
            },
            Q(El::List(f), j) => match self.ring {
                Some(r) => poly_elem(r.drop_gen(j).from_dense(&f)),
                None => self.plain(El::List(f)),
            },
            Below(f) => {
                let d = match &self.k {
                    Dom::Alg(_) => Dom::QQ,
                    k => k.dom(),
                };
                match self.ring {
                    Some(r) => poly_elem(r.with_domain(d).from_dense(&f)),
                    None => plain(&d, El::List(f)),
                }
            }
            Val::Nested(c) => self.plain(c),
            Q(c, _) | C(c) => elem(&self.k, c),
            I(NINF) => Obj::Float(f64::NEG_INFINITY),
            I(n) => Obj::Int(Int::from(n)),
            N(n) => Obj::Int(n),
            S(n) => Obj::Expr(crate::expr::Expr::integer(n)),
            B(b) => Obj::Bool(b),
            Val::None => Obj::None,
            M(m) => {
                let one = |i: &i64| {
                    if *i == NINF {
                        Obj::Float(f64::NEG_INFINITY)
                    } else {
                        Obj::Int(Int::from(*i))
                    }
                };
                Obj::tuple(m.iter().map(one).collect())
            }
            T(v) => Obj::tuple(all(v)),
            L(v) => Obj::list(all(v)),
        }
    }

    fn plain(&self, c: El) -> Obj {
        plain(&self.k, c)
    }
}

pub(super) fn plain(k: &Dom, c: El) -> Obj {
    match c {
        El::List(v) => Obj::list(v.into_iter().map(|c| plain(k, c)).collect()),
        c => elem(k, c),
    }
}

fn ps(v: Vec<Dmp>) -> Val {
    L(v.into_iter().map(P).collect())
}

fn two((a, b): (Dmp, Dmp)) -> Val {
    T(vec![P(a), P(b)])
}

fn three((a, b, c): (Dmp, Dmp, Dmp)) -> Val {
    T(vec![P(a), P(b), P(c)])
}

fn factors(v: Vec<(Dmp, i64)>) -> Val {
    L(v.into_iter().map(|(f, k)| T(vec![P(f), I(k)])).collect())
}

fn with_coeff((c, v): (El, Vec<(Dmp, i64)>)) -> Val {
    T(vec![C(c), factors(v)])
}

fn lowered(c: Dmp, u: usize) -> Val {
    if u == 0 {
        match c.into_iter().next() {
            Some(c) => C(c),
            None => not_ported("the content of a polynomial at level 0"),
        }
    } else {
        Q(El::List(c), 0)
    }
}

/// The places in a list of `n` that are the indices in a permutation.
pub(super) fn places(p: &[Obj], n: usize) -> Vec<usize> {
    let place = |i: &Obj| {
        crate::polys::matrices::place(small(i), n)
            .unwrap_or_else(|| raise(ErrorKind::IndexError, "list assignment index out of range"))
    };
    p.iter().take(n).map(place).collect()
}

/// `ring.to_dense(o)` for an element of `ring` or of its domain.
pub(super) fn ring_poly(ring: &Arc<PolyRing>, o: &Obj) -> Dmp {
    let u = ring.ngens() - 1;
    let x = Src {
        k: ring.domain.clone(),
        u,
        pos: &[],
        extra: &[],
        kw: &[],
        ring: Some(ring),
        domain: true,
    };
    x.poly(o, u)
}

/// `f.to_dense()` of an element of the ring: nested lists of coefficients.
pub(super) fn dense_list(ring: &Arc<PolyRing>, f: &Obj) -> Obj {
    plain(&ring.domain, El::List(ring_poly(ring, f)))
}

/// A `dmp_*` or `dup_*` function by the rest of its name; `None` when it is
/// not in the table.
fn dense(name: &str, dup: bool, x: &Src) -> Option<Val> {
    let (k, u) = (&x.k, x.u);
    let zz = |x: &Src| {
        if !x.k.is_zz() {
            not_ported("a function for ZZ over another domain");
        }
    };
    // (what SymPy's function does not look at, and fails on later)
    match name {
        "qq_i_factor" if !matches!(k, Dom::QQI | Dom::Alg(_)) => raise(
            ErrorKind::AttributeError,
            "no attribute 'as_AlgebraicField'",
        ),
        "zz_i_factor" if !matches!(k, Dom::ZZI | Dom::QQI | Dom::Alg(_)) => raise(
            ErrorKind::AttributeError,
            "no attribute 'as_AlgebraicField'",
        ),
        "qq_i_factor" | "zz_i_factor" if matches!(k, Dom::Alg(_)) => {
            not_ported("a function for Gaussian numbers over another domain")
        }
        "zz_mignotte_bound" if k.is_zz() && db::dmp_zero_p(&x.p(0), u) => {
            not_ported("the Mignotte bound of 0")
        }
        "zz_collins_resultant" | "qq_collins_resultant" | "primitive" | "rr_lcm"
            if !dup && u == 0 =>
        {
            not_ported("a function for several variables at level 0")
        }
        // (0 for a zero polynomial, whatever the domain)
        "qq_collins_resultant"
            if k.is_zz() || db::dmp_zero_p(&x.p(0), u) || db::dmp_zero_p(&x.p(1), u) => {}
        "qq_collins_resultant" | "qq_heu_gcd" if !k.is_qq() => {
            not_ported("a function for QQ over another domain")
        }
        "add_term" | "sub_term" | "mul_term"
            if u > 0 && x.ring.is_none() && !matches!(x.arg(1), Obj::List(_)) =>
        {
            not_ported("a term of another level")
        }
        "ground_nth" if x.list(1).len() != u + 1 => not_ported("too few or too many exponents"),
        "trunc" | "content" | "permute" if !dup && u == 0 && x.shape(0).is_empty() => {
            not_ported("a function for several variables at level 0")
        }
        "eval_tail" if x.ring.is_none() && u == 0 && x.p(0).is_empty() => return Some(L(vec![])),
        "zz_irreducible_p" if k.is_zz() && x.p(0).is_empty() => return Some(Val::None),
        "inflate" if !dup && x.list(1).len() <= u => not_ported("too few exponents to inflate"),
        "gff_list" | "euclidean_prs" | "primitive_prs" if u > 0 => raise(
            ErrorKind::MultivariatePolynomialError,
            "a polynomial in one variable is needed",
        ),
        _ => {}
    }
    Some(match name {
        // densearith
        "add_term" => P(da::dmp_add_term(&x.p(0), &x.q(1), x.n(2), u, k)),
        "sub_term" => P(da::dmp_sub_term(&x.p(0), &x.q(1), x.n(2), u, k)),
        "mul_term" => P(da::dmp_mul_term(&x.p(0), &x.q(1), x.n(2), u, k)),
        "add_ground" => P(da::dmp_add_ground(&x.p(0), &x.c(1), u, k)),
        "sub_ground" => P(da::dmp_sub_ground(&x.p(0), &x.c(1), u, k)),
        "mul_ground" => P(da::dmp_mul_ground(&x.p(0), &x.c(1), u, k)),
        "quo_ground" => P(da::dmp_quo_ground(&x.p(0), &x.c(1), u, k)),
        "exquo_ground" => P(da::dmp_exquo_ground(&x.p(0), &x.c(1), u, k)),
        "lshift" => P(da::dup_lshift(&x.p(0), x.n(1), k)),
        "rshift" => P(da::dup_rshift(&x.p(0), x.n(1))),
        "abs" => P(da::dmp_abs(&x.p(0), u, k)),
        "neg" => P(da::dmp_neg(&x.p(0), u, k)),
        "add" => P(da::dmp_add(&x.p(0), &x.p(1), u, k)),
        "sub" => P(da::dmp_sub(&x.p(0), &x.p(1), u, k)),
        "add_mul" => P(da::dmp_add_mul(&x.p(0), &x.p(1), &x.p(2), u, k)),
        "sub_mul" => P(da::dmp_sub_mul(&x.p(0), &x.p(1), &x.p(2), u, k)),
        "mul" => P(da::dmp_mul(&x.p(0), &x.p(1), u, k)),
        "sqr" => P(da::dmp_sqr(&x.p(0), u, k)),
        "pow" => P(da::dmp_pow(&x.p(0), x.i(1), u, k)),
        "pdiv" => two(da::dmp_pdiv(&x.p(0), &x.p(1), u, k)),
        "prem" => P(da::dmp_prem(&x.p(0), &x.p(1), u, k)),
        "pquo" => P(da::dmp_pquo(&x.p(0), &x.p(1), u, k)),
        "pexquo" => P(da::dmp_pexquo(&x.p(0), &x.p(1), u, k)),
        "rr_div" | "ff_div" if db::dmp_zero_p(&x.shape(1), u) => {
            raise(ErrorKind::ZeroDivisionError, "polynomial division")
        }
        "rr_div" => two(da::dmp_div_as(&x.p(0), &x.p(1), u, k, false)),
        "ff_div" => two(da::dmp_div_as(&x.p(0), &x.p(1), u, k, true)),
        "div" => two(da::dmp_div(&x.p(0), &x.p(1), u, k)),
        "rem" => P(da::dmp_rem(&x.p(0), &x.p(1), u, k)),
        "quo" => P(da::dmp_quo(&x.p(0), &x.p(1), u, k)),
        "exquo" => P(da::dmp_exquo(&x.p(0), &x.p(1), u, k)),
        "max_norm" => C(da::dmp_max_norm(&x.p(0), u, k)),
        "l1_norm" => C(da::dmp_l1_norm(&x.p(0), u, k)),
        "l2_norm_squared" => C(da::dmp_l2_norm_squared(&x.p(0), u, k)),
        "expand" => P(da::dmp_expand(&x.ps(0), u, k)),

        // densebasic
        "LC" | "TC" => {
            let f = x.p(0);
            let c = if name == "LC" { f.first() } else { f.last() };
            Q(c.cloned().unwrap_or_else(|| k.zero()), 0)
        }
        "ground_LC" => C(db::dmp_ground_lc(&x.p(0), u, k)),
        "ground_TC" => C(db::dmp_ground_tc(&x.p(0), u, k)),
        "true_LT" => {
            let (m, c) = db::dmp_true_lt(&x.p(0), u, k);
            T(vec![M(m), C(c)])
        }
        "degree" => I(db::dmp_degree(&x.p(0), u)),
        "degree_in" => I(db::dmp_degree_in(&x.p(0), x.i(1), u)),
        "degree_list" => M(db::dmp_degree_list(&x.p(0), u)),
        "strip" => P(db::dmp_strip(x.p(0), u)),
        "reverse" => P(db::dup_reverse(&x.p(0))),
        "copy" => P(x.p(0)),
        "nth" if dup => C(db::dup_nth(&x.p(0), x.i(1), k)),
        // (the zero polynomial `dmp_zero(-1)`)
        "nth" if u == 0 && x.i(1) >= x.p(0).len() as i64 => L(vec![]),
        "nth" if u == 0 && x.i(1) >= 0 => C(db::dup_nth(&x.p(0), x.i(1), k)),
        "nth" => Q(El::List(db::dmp_nth(&x.p(0), x.i(1), u)), 0),
        "ground_nth" => C(db::dmp_ground_nth(&x.p(0), &monom(x.arg(1)), u, k)),
        "zero_p" => B(db::dmp_zero_p(&x.p(0), u)),
        "zero" => P(db::dmp_zero(u)),
        "one_p" => B(db::dmp_one_p(&x.p(0), u, k)),
        "one" => P(db::dmp_one(u, k)),
        "negative_p" => B(db::dmp_negative_p(&x.p(0), u, k)),
        "positive_p" => B(db::dmp_positive_p(&x.p(0), u, k)),
        "zeros" => {
            let v = db::zero_els(x.n(0), u + 1, k);
            L(v.into_iter().map(|c| Q(c, 0)).collect())
        }
        "swap" => P(db::dmp_swap(&x.p(0), x.i(1), x.i(2), u, k)),
        "permute" => {
            let p = places(&x.list(1), u + 1);
            P(db::dmp_permute(&x.p(0), &p, u, k))
        }
        "raise" => P(db::dmp_raise(&x.p(0), x.n(1), u)),
        "deflate" if dup => {
            let (j, f) = db::dup_deflate(&x.p(0));
            T(vec![I(j), P(f)])
        }
        "deflate" => {
            let (j, f) = db::dmp_deflate(&x.p(0), u, k);
            T(vec![M(j), P(f)])
        }
        "multi_deflate" => {
            if !matches!(x.arg(0), Obj::Tuple(_)) {
                not_ported("multi_deflate of a list");
            }
            let (j, v) = if dup {
                let (j, v) = db::dup_multi_deflate(&x.ps(0));
                (I(j), v)
            } else {
                let (j, v) = db::dmp_multi_deflate(&x.ps(0), u, k);
                (M(j), v)
            };
            T(vec![j, T(v.into_iter().map(P).collect())])
        }
        "inflate" if dup => P(db::dup_inflate(&x.p(0), x.i(1), k)),
        "inflate" => P(db::dmp_inflate(&x.p(0), &monom(x.arg(1)), u, k)),
        "exclude" => {
            let (j, f, v) = db::dmp_exclude(&x.p(0), u, k);
            let j = j.into_iter().map(|j| I(j as i64)).collect();
            T(vec![L(j), P(f), I(v as i64)])
        }
        "include" => {
            let j: Vec<usize> = x.list(1).iter().map(|i| small(i) as usize).collect();
            P(db::dmp_include(&x.p(0), &j, u, k))
        }
        "terms_gcd" if dup => {
            let (j, f) = db::dup_terms_gcd(&x.p(0));
            T(vec![I(j), P(f)])
        }
        "terms_gcd" => {
            let (j, f) = db::dmp_terms_gcd(&x.p(0), u, k);
            T(vec![M(j), P(f)])
        }
        "list_terms" => {
            let order =
                x.kw.iter()
                    .find(|(k, _)| k == "order")
                    .map(|(_, v)| v)
                    .or(x.extra.first())
                    .filter(|o| !matches!(o, Obj::None))
                    .map(options::monomial_key);
            let v = db::dmp_list_terms(&x.p(0), u, k, order.as_ref());
            L(v.into_iter().map(|(m, c)| T(vec![M(m), C(c)])).collect())
        }
        "random" if dup => P(db::dup_random(x.i(0), x.i(1), x.i(2), k)),
        "slice" if u == 0 => P(db::dup_slice(&x.p(0), x.n(1), x.n(2), k)),
        "slice" => P(db::dmp_slice_in(&x.p(0), x.i(1), x.i(2), 0, u, k)),

        // densetools
        "integrate" => P(dt::dmp_integrate(&x.p(0), x.i(1), u, k)),
        "integrate_in" => P(dt::dmp_integrate_in(&x.p(0), x.i(1), level(x, 2), u, k)),
        "diff" => P(dt::dmp_diff(&x.p(0), x.i(1), u, k)),
        "diff_in" => P(dt::dmp_diff_in(&x.p(0), x.i(1), level(x, 2), u, k)),
        "eval" => Q(dt::dmp_eval_in(&x.p(0), &x.c(1), 0, u, k), 0),
        "eval_in" => {
            let j = level(x, 2);
            Q(dt::dmp_eval_in(&x.p(0), &x.c(1), j, u, k), j)
        }
        "diff_eval_in" => {
            let j = level(x, 3);
            Q(dt::dmp_diff_eval_in(&x.p(0), x.i(1), &x.c(2), j, u, k), j)
        }
        "eval_tail" => match (dt::dmp_eval_tail(&x.p(0), &x.cs(1), u, k), x.ring) {
            (El::List(f), Some(r)) => {
                let keep = r.ngens() - x.list(1).len();
                let r = r.with_symbols(r.symbols[..keep].to_vec());
                return Some(C(El::Poly(Box::new(r.from_dense(&f)))));
            }
            (c, _) => Q(c, 0),
        },
        "trunc" if dup => P(dt::dup_trunc(&x.p(0), &x.c(1), k)),
        "trunc" => P(dt::dmp_trunc(&x.p(0), &list(x.q(1)), u, k)),
        "ground_trunc" => P(dt::dmp_ground_trunc(&x.p(0), &x.c(1), u, k)),
        "monic" | "ground_monic" => P(dt::dmp_ground_monic(&x.p(0), u, k)),
        "content" if !dup => lowered(et::dmp_content(&x.p(0), u, k), u),
        "content" | "ground_content" => C(dt::dmp_ground_content(&x.p(0), u, k)),
        "primitive" if !dup && u > 0 => {
            let (c, f) = et::dmp_primitive(&x.p(0), u, k);
            T(vec![Q(El::List(c), 0), P(f)])
        }
        "primitive" | "ground_primitive" => {
            let (c, f) = dt::dmp_ground_primitive(&x.p(0), u, k);
            T(vec![C(c), P(f)])
        }
        "extract" | "ground_extract" => {
            let (c, f, g) = dt::dmp_ground_extract(&x.p(0), &x.p(1), u, k);
            T(vec![C(c), P(f), P(g)])
        }
        "real_imag" if x.ring.is_some() => return None,
        "real_imag" => two(dt::dup_real_imag(&x.p(0), k)),
        "mirror" => P(dt::dup_mirror(&x.p(0), k)),
        "scale" => P(dt::dup_scale(&x.p(0), &x.c(1), k)),
        "shift" if dup => P(dt::dup_shift(&x.p(0), &x.c(1), k)),
        "shift" => P(dt::dmp_shift(&x.p(0), &x.cs(1), u, k)),
        "transform" => P(dt::dup_transform(&x.p(0), &x.p(1), &x.p(2), k)),
        "compose" => P(dt::dmp_compose(&x.p(0), &x.p(1), u, k)),
        "decompose" => ps(dt::dup_decompose(&x.p(0), k)),
        "lift" => match dt::dmp_lift(&x.p(0), u, k) {
            El::List(f) => Below(f),
            _ => not_ported("dmp_lift to an element"),
        },
        "sign_variations" => I(dt::dup_sign_variations(&x.p(0), k)),
        "clear_denoms" => {
            let convert =
                x.kw.iter()
                    .find(|(k, _)| k == "convert")
                    .is_some_and(|(_, v)| v.truthy());
            let k1 = match x.extra {
                [] | [Obj::None] => None,
                [Obj::Domain(d)] => Some(d),
                _ => return None,
            };
            let (c, f) = dt::dmp_clear_denoms(&x.p(0), u, k, k1, convert);
            let ring = match k1 {
                Some(d) => d.clone(),
                None if k.has_assoc_ring() => k.get_ring(),
                None => k.clone(),
            };
            let to = if convert { &ring } else { k };
            let f = match x.ring {
                Some(r) => poly_elem(r.with_domain(to.clone()).from_dense(&f)),
                None => plain(to, El::List(f)),
            };
            return Some(Raw::pair(elem(&ring, c), f));
        }
        "revert" if !dup && u > 0 => raise(
            ErrorKind::MultivariatePolynomialError,
            "dmp_revert of a multivariate polynomial",
        ),
        "revert" => P(dt::dup_revert(&x.p(0), x.i(1), k)),

        // euclidtools
        "half_gcdex" => two(et::dmp_half_gcdex(&x.p(0), &x.p(1), u, k)),
        "gcdex" => three(et::dmp_gcdex(&x.p(0), &x.p(1), u, k)),
        "invert" => P(et::dmp_invert(&x.p(0), &x.p(1), u, k)),
        "euclidean_prs" if u == 0 => ps(et::dup_euclidean_prs(&x.p(0), &x.p(1), k)),
        "primitive_prs" if u == 0 => ps(et::dup_primitive_prs(&x.p(0), &x.p(1), k)),
        "inner_subresultants" if !dup => {
            let (v, c) = et::dmp_inner_subresultants(&x.p(0), &x.p(1), u, k);
            // (`sres` stays a list of lists)
            let c: Vec<Obj> = c.into_iter().map(|c| x.plain(c)).collect();
            let v = x.obj(ps(v));
            RAW.with(|r| *r.borrow_mut() = Some(Obj::tuple(vec![v, Obj::list(c)])));
            Val::None
        }
        "inner_subresultants" => {
            let (v, c) = et::dup_inner_subresultants(&x.p(0), &x.p(1), k);
            T(vec![ps(v), L(c.into_iter().map(C).collect())])
        }
        "subresultants" => ps(et::dmp_subresultants(&x.p(0), &x.p(1), u, k)),
        "prs_resultant" => {
            let (c, v) = et::dmp_prs_resultant(&x.p(0), &x.p(1), u, k);
            T(vec![Q(c, 0), ps(v)])
        }
        "zz_modular_resultant" => {
            zz(x);
            let p = x.int(2);
            Q(et::dmp_zz_modular_resultant(&x.p(0), &x.p(1), &p, u), 0)
        }
        "zz_collins_resultant" => {
            zz(x);
            Q(
                El::List(et::dmp_zz_collins_resultant(&x.p(0), &x.p(1), u)),
                0,
            )
        }
        "qq_collins_resultant" => Q(
            El::List(et::dmp_qq_collins_resultant(&x.p(0), &x.p(1), u, k)),
            0,
        ),
        "resultant" => Q(et::dmp_resultant(&x.p(0), &x.p(1), u, k), 0),
        "discriminant" => Q(et::dmp_discriminant(&x.p(0), u, k), 0),
        "rr_prs_gcd" => three(et::dmp_rr_prs_gcd(&x.p(0), &x.p(1), u, k)),
        "ff_prs_gcd" => three(et::dmp_ff_prs_gcd(&x.p(0), &x.p(1), u, k)),
        "zz_heu_gcd" => {
            zz(x);
            three(et::dmp_zz_heu_gcd(&x.p(0), &x.p(1), u))
        }
        "qq_heu_gcd" => three(et::dmp_qq_heu_gcd(&x.p(0), &x.p(1), u, k)),
        "inner_gcd" => three(et::dmp_inner_gcd(&x.p(0), &x.p(1), u, k)),
        "gcd" => P(et::dmp_gcd(&x.p(0), &x.p(1), u, k)),
        "lcm" => P(et::dmp_lcm(&x.p(0), &x.p(1), u, k)),
        "ff_lcm" if k.is_field() => P(et::dmp_lcm(&x.p(0), &x.p(1), u, k)),
        "rr_lcm" if !k.is_field() => P(et::dmp_lcm(&x.p(0), &x.p(1), u, k)),
        "cancel" => {
            if x.flag("include", true) {
                two(et::dmp_cancel_include(&x.p(0), &x.p(1), u, k))
            } else {
                let (a, b, f, g) = et::dmp_cancel(&x.p(0), &x.p(1), u, k);
                let r = if k.is_field() && k.has_assoc_ring() {
                    k.get_ring()
                } else {
                    k.clone()
                };
                return Some(Raw::all(vec![
                    elem(&r, a),
                    elem(&r, b),
                    x.obj(P(f)),
                    x.obj(P(g)),
                ]));
            }
        }

        // sqfreetools
        "sqf_p" if dup => B(sq::dup_sqf_p(&x.p(0), k)),
        "sqf_p" => B(sq::dmp_sqf_p(&x.p(0), u, k)),
        "norm" => Below(sq::dmp_norm(&x.p(0), u, k)),
        "sqf_norm" => {
            let (s, g, r) = sq::dmp_sqf_norm(&x.p(0), u, k);
            let s = if dup {
                I(s[0])
            } else {
                L(s.into_iter().map(I).collect())
            };
            T(vec![s, P(g), Below(r)])
        }
        "sqf_part" => P(sq::dmp_sqf_part(&x.p(0), u, k)),
        "sqf_list" => with_coeff(sq::dmp_sqf_list(&x.p(0), u, k, x.flag("all", false))),
        "sqf_list_include" => factors(sq::dmp_sqf_list_include(
            &x.p(0),
            u,
            k,
            x.flag("all", false),
        )),
        "gff_list" if u == 0 => factors(sq::dup_gff_list(&x.p(0), k)),

        // factortools
        "trial_division" => factors(ft::dmp_trial_division(&x.p(0), &x.ps(1), u, k)),
        "zz_mignotte_bound" => {
            zz(x);
            if dup {
                // (an Integer: binomial gives one)
                S(ft::dup_zz_mignotte_bound(&x.p(0)))
            } else {
                N(ft::dmp_zz_mignotte_bound(&x.p(0), u))
            }
        }
        "zz_hensel_step" => {
            zz(x);
            let m = x.int(0);
            let (a, b, c, d) =
                ft::dup_zz_hensel_step(&m, &x.p(1), &x.p(2), &x.p(3), &x.p(4), &x.p(5));
            T(vec![P(a), P(b), P(c), P(d)])
        }
        "zz_hensel_lift" => {
            zz(x);
            ps(ft::dup_zz_hensel_lift(
                &x.int(0),
                &x.p(1),
                &x.ps(2),
                x.n(3) as u64,
            ))
        }
        "zz_irreducible_p" => {
            zz(x);
            // None when Eisenstein's criterion says nothing
            if ft::dup_zz_irreducible_p(&x.p(0)) {
                B(true)
            } else {
                Val::None
            }
        }
        "cyclotomic_p" => B(ft::dup_cyclotomic_p(
            &x.p(0),
            k,
            x.flag("irreducible", false),
        )),
        "zz_cyclotomic_poly" => P(ft::dup_zz_cyclotomic_poly(&x.int(0), k)),
        "zz_cyclotomic_factor" => {
            zz(x);
            ft::dup_zz_cyclotomic_factor(&x.p(0)).map_or(Val::None, ps)
        }
        "zz_factor_sqf" => {
            zz(x);
            let (c, v) = ft::dup_zz_factor_sqf(&x.p(0));
            T(vec![C(c), ps(v)])
        }
        "zz_factor" => {
            zz(x);
            with_coeff(ft::dmp_zz_factor(&x.p(0), u))
        }
        "qq_i_factor" => with_coeff(ft::dmp_qq_i_factor(&x.p(0), u)),
        "zz_i_factor" => with_coeff(ft::dmp_zz_i_factor(&x.p(0), u)),
        "ext_factor" => with_coeff(ft::dmp_ext_factor(&x.p(0), u, k)),
        "gf_factor" if u == 0 => with_coeff(ft::dup_gf_factor(&x.p(0), k)),
        "factor_list" => with_coeff(ft::dmp_factor_list(&x.p(0), u, k)),
        "factor_list_include" => factors(ft::dmp_factor_list_include(&x.p(0), u, k)),
        "irreducible_p" => B(ft::dmp_irreducible_p(&x.p(0), u, k)),
        "zz_wang_non_divisors" => {
            zz(x);
            match ft::dmp_zz_wang_non_divisors(&x.cs(0), &x.c(1), &x.c(2)) {
                Some(v) => L(v.into_iter().map(N).collect()),
                None => Val::None,
            }
        }
        "zz_diophantine" if dup => {
            let v = ft::dup_zz_diophantine(&x.ps(0), small(x.arg(1)) as usize, &x.int(2));
            ps(v)
        }
        "zz_diophantine" if !dup => {
            zz(x);
            if u > 0 && x.list(2).is_empty() {
                type_error("the polynomials are no univariate ones");
            }
            let v = ft::dmp_zz_diophantine(&x.ps(0), &x.p(1), &x.cs(2), x.i(3), &x.int(4), u);
            ps(v)
        }
        "zz_wang" => {
            zz(x);
            let named = |name| x.kw.iter().find(|(k, _)| k == name).map(|(_, v)| v);
            // (a function has them behind the domain, a method behind f)
            let more = if x.ring.is_some() {
                &x.pos[1.min(x.pos.len())..]
            } else {
                x.extra
            };
            let option = |name, i: usize| {
                let v = named(name).or(more.get(i));
                v.filter(|v| !matches!(v, Obj::None))
            };
            let modulus = option("mod", 0).map(small);
            let seed = match option("seed", 1) {
                None => None,
                Some(v @ (Obj::List(_) | Obj::Tuple(_))) => Some(ints(v)),
                Some(_) => return None,
            };
            ps(ft::dmp_zz_wang_seeded(&x.p(0), u, modulus, seed.as_deref()))
        }
        "zz_wang_lead_coeffs" if u > 0 => {
            zz(x);
            let r = x.ring?;
            let head = r.with_symbols(r.symbols[..1].to_vec());
            let tail = r.drop_gen(0);
            let t: Vec<(Dmp, i64)> = super::dispatch::iterate(x.arg(1))
                .iter()
                .map(|t| match items(t).as_deref() {
                    Some([t, k]) => (ring_poly(&tail, t), small(k)),
                    _ => type_error("a pair expected"),
                })
                .collect();
            let h: Vec<Dmp> = x.list(4).iter().map(|h| ring_poly(&head, h)).collect();
            let (e, a) = (x.cs(3), x.cs(5));
            if t.len() < e.len() || h.iter().any(|h| h.is_empty()) || e.iter().any(|e| k.is_zero(e))
            {
                return None;
            }
            let (f, h, c) = ft::dmp_zz_wang_lead_coeffs(&x.p(0), &t, &x.c(2), &e, &h, &a, u);
            let of = |r: &Arc<PolyRing>, v: Vec<Dmp>| {
                Obj::list(v.iter().map(|f| poly_elem(r.from_dense(f))).collect())
            };
            Raw::all(vec![
                poly_elem(r.from_dense(&f)),
                of(&head, h),
                of(&tail, c),
            ])
        }
        "zz_wang_hensel_lifting" if u > 0 => {
            zz(x);
            let (h, lc) = match x.ring {
                Some(r) => {
                    let head = r.with_symbols(r.symbols[..1].to_vec());
                    let tail = r.drop_gen(0);
                    let of =
                        |r: &Arc<PolyRing>, i| x.list(i).iter().map(|o| ring_poly(r, o)).collect();
                    (of(&head, 1), of(&tail, 2))
                }
                None => {
                    let of = |i| x.list(i).iter().map(|o| list(nested(k, o))).collect();
                    (of(1), of(2))
                }
            };
            let (h, lc): (Vec<Dmp>, Vec<Dmp>) = (h, lc);
            ps(ft::dmp_zz_wang_hensel_lifting(
                &x.p(0),
                &h,
                &lc,
                &x.cs(3),
                &x.int(4),
                u,
            ))
        }
        _ => return None,
    })
}

/// A generator index of an `_in` function.
fn level(x: &Src, i: usize) -> usize {
    let j = x.i(i);
    if j < 0 || j as usize > x.u {
        crate::error::raise(
            crate::error::ErrorKind::IndexError,
            format!("0 <= j <= {} expected, got {j}", x.u),
        );
    }
    j as usize
}

/// Results that are objects already.
struct Raw;

impl Raw {
    fn all(v: Vec<Obj>) -> Val {
        // (an object in a domain of its own stands for itself)
        RAW.with(|r| *r.borrow_mut() = Some(Obj::tuple(v)));
        Val::None
    }

    fn pair(a: Obj, b: Obj) -> Val {
        Raw::all(vec![a, b])
    }
}

thread_local! {
    static RAW: RefCell<Option<Obj>> = const { RefCell::new(None) };
}

fn run(name: &str, dup: bool, x: &Src) -> Option<Obj> {
    let v = dense(name, dup, x)?;
    if let Some(o) = RAW.with(|r| r.borrow_mut().take()) {
        return Some(o);
    }
    if let C(El::Poly(p)) = &v
        && name == "eval_tail"
    {
        return Some(poly_elem((**p).clone()));
    }
    Some(x.obj(v))
}

/// `R.dup_add(f, g)` and the like; `None` for a name that is not here.
pub(super) fn ring_method(
    r: &Arc<PolyRing>,
    name: &str,
    pos: &[Obj],
    kw: &[(String, Obj)],
) -> Option<Obj> {
    if name.starts_with("gf_") || name.starts_with("fateman") {
        return None;
    }
    let (dup, rest) = match (name.strip_prefix("dup_"), name.strip_prefix("dmp_")) {
        (Some(n), _) => (true, n),
        (_, Some(n)) => (false, n),
        _ => return None,
    };
    if r.ngens() == 0 {
        return None;
    }
    if dup && r.ngens() != 1 {
        if rest == "real_imag" {
            // self.wrap(f).drop(1).to_dense()
            let Some(Obj::Elem(e)) = pos.first() else {
                return None;
            };
            let head = r.with_symbols(r.symbols[..1].to_vec());
            let mut f = head.zero();
            for (m, c) in e.1.as_poly().d.iter() {
                if m[1..].iter().any(|e| *e != 0) {
                    return None;
                }
                f.d.insert(m[..1].to_vec(), c.clone());
            }
            let (a, b) = dt::dup_real_imag(&f.to_dense(), &r.domain);
            let of = |f: Dmp| poly_elem(r.from_dense(&f));
            return Some(Obj::tuple(vec![of(a), of(b)]));
        }
        return None;
    }
    let x = Src {
        k: r.domain.clone(),
        u: r.ngens() - 1,
        pos,
        extra: &[],
        kw,
        ring: Some(r),
        domain: true,
    };
    run(rest, dup, &x)
}

/// Methods of a `PolyElement` that go through the dense layer.
pub(super) fn elem_method(p: &PolyElem, name: &str, pos: &[Obj]) -> Option<Obj> {
    let r = &p.ring;
    let one = r.ngens() == 1;
    let rest = match name {
        "half_gcdex" | "gcdex" | "discriminant" | "decompose" | "gff_list" | "norm"
        | "sqf_norm" | "sqf_part" | "sqf_list" | "factor_list" => name,
        "resultant" => "resultant",
        "shift" if one => "shift",
        "shift_list" => "shift",
        _ => return None,
    };
    if matches!(name, "decompose" | "gff_list" | "shift") && !one {
        crate::error::raise(
            crate::error::ErrorKind::MultivariatePolynomialError,
            "polynomial decomposition",
        );
    }
    let mut args = vec![poly_elem(p.clone())];
    args.extend(pos.iter().cloned());
    let dup = one && !matches!(name, "shift_list" | "sqf_norm" | "norm");
    let prefix = if dup { "dup_" } else { "dmp_" };
    ring_method(r, &format!("{prefix}{rest}"), &args, &[])
}

/// The functions of the dense modules.
/// `dup_apply_pairs(f, g, h, args, K)`, `dmp_apply_pairs(f, g, h, args, u, K)`.
fn apply_pairs(name: &str, mut args: Args) -> Obj {
    let required = |o: Option<Obj>| o.expect("required");
    let [f, g, h, more, u, k] = if name == "dup_apply_pairs" {
        let [f, g, h, more, k] = args.bind(["f", "g", "h", "args", "K"], 5).map(required);
        [f, g, h, more, Obj::Int(Int::from(0)), k]
    } else {
        args.bind(["f", "g", "h", "args", "u", "K"], 6)
            .map(required)
    };
    let Obj::Domain(k) = k else {
        not_ported(format!("a {} as a domain", type_name(&k)));
    };
    let list = |o: &Obj| items(o).unwrap_or_else(|| type_error("expected a list"));
    pairs(&list(&f), &list(&g), &h, &list(&more), small(&u), &k)
}

fn pairs(f: &[Obj], g: &[Obj], h: &Obj, more: &[Obj], u: i64, k: &Dom) -> Obj {
    let zero = || match u {
        0 => elem(k, k.zero()),
        _ => (1..u).fold(Obj::list(vec![]), |z, _| Obj::list(vec![z])),
    };
    let n = f.len().max(g.len());
    let at = |v: &[Obj], i: usize| match (i + v.len()).checked_sub(n) {
        Some(j) => v[j].clone(),
        None => zero(),
    };
    let list = |o: &Obj| items(o).unwrap_or_else(|| type_error("expected a list"));
    let one = |i: usize| {
        let (a, b) = (at(f, i), at(g, i));
        if u == 0 {
            let all = [a, b].into_iter().chain(more.iter().cloned());
            super::eval::call(h, all.collect(), vec![])
        } else {
            pairs(&list(&a), &list(&b), h, more, u - 1, k)
        }
    };
    // dup_strip, dmp_strip
    fn is_zero(o: &Obj, u: i64) -> bool {
        match u {
            0 => !o.truthy(),
            _ => items(o).is_some_and(|v| match v.as_slice() {
                [] => u == 1,
                [z] => u > 1 && is_zero(z, u - 1),
                _ => false,
            }),
        }
    }
    let v: Vec<Obj> = (0..n).map(one).collect();
    let v: Vec<Obj> = v.into_iter().skip_while(|o| is_zero(o, u)).collect();
    Obj::list(if v.is_empty() && u > 0 {
        vec![zero()]
    } else {
        v
    })
}

/// The functions where an empty list above the level of the coefficients
/// does not give what SymPy gives.
const EMPTY: &[&str] = &[
    "dmp_add",
    "dmp_add_term",
    "dmp_cancel",
    "dmp_compose",
    "dmp_content",
    "dmp_eval",
    "dmp_eval_in",
    "dmp_exclude",
    "dmp_factor_list",
    "dmp_factor_list_include",
    "dmp_gcd",
    "dmp_ground_LC",
    "dmp_ground_TC",
    "dmp_ground_extract",
    "dmp_ground_monic",
    "dmp_ground_primitive",
    "dmp_inflate",
    "dmp_inner_gcd",
    "dmp_inner_subresultants",
    "dmp_irreducible_p",
    "dmp_lcm",
    "dmp_max_norm",
    "dmp_mul",
    "dmp_mul_term",
    "dmp_negative_p",
    "dmp_pdiv",
    "dmp_pexquo",
    "dmp_positive_p",
    "dmp_pow",
    "dmp_pquo",
    "dmp_prem",
    "dmp_primitive",
    "dmp_prs_resultant",
    "dmp_resultant",
    "dmp_sqf_list",
    "dmp_sqf_list_include",
    "dmp_sqf_part",
    "dmp_sqr",
    "dmp_strip",
    "dmp_sub",
    "dmp_subresultants",
    "dmp_terms_gcd",
    "dmp_true_LT",
    "dmp_zz_factor",
    "dmp_zz_mignotte_bound",
];

/// The functions that always raise TypeError for a polynomial of a higher
/// level than they are told.
const FAIL_TOO_DEEP: &[&str] = &[
    "dmp_abs",
    "dmp_cancel",
    "dmp_content",
    "dmp_eval_tail",
    "dmp_gcd",
    "dmp_ground_trunc",
    "dmp_inner_gcd",
    "dmp_integrate",
    "dmp_l1_norm",
    "dmp_l2_norm_squared",
    "dmp_lcm",
    "dmp_max_norm",
    "dmp_mul",
    "dmp_neg",
    "dmp_normal",
    "dmp_pow",
    "dmp_primitive",
    "dmp_quo_ground",
    "dmp_sqf_part",
    "dmp_sqr",
    "dmp_sub",
    "dmp_validate",
    "dmp_zz_mignotte_bound",
    "dup_abs",
    "dup_cancel",
    "dup_eval",
    "dup_gcd",
    "dup_inflate",
    "dup_inner_gcd",
    "dup_integrate",
    "dup_l1_norm",
    "dup_l2_norm_squared",
    "dup_lcm",
    "dup_max_norm",
    "dup_mul",
    "dup_neg",
    "dup_normal",
    "dup_pow",
    "dup_quo_ground",
    "dup_sqf_part",
    "dup_sqr",
    "dup_sub",
    "dup_zz_mignotte_bound",
];

/// The functions that always raise TypeError for one of a lower level.
static FAIL_TOO_SHALLOW: &[&str] = &[
    "dmp_abs",
    "dmp_add",
    "dmp_cancel",
    "dmp_content",
    "dmp_copy",
    "dmp_deflate",
    "dmp_degree_list",
    "dmp_eject",
    "dmp_eval_tail",
    "dmp_exclude",
    "dmp_factor_list",
    "dmp_factor_list_include",
    "dmp_gcd",
    "dmp_ground_trunc",
    "dmp_include",
    "dmp_inject",
    "dmp_inner_gcd",
    "dmp_inner_subresultants",
    "dmp_integrate",
    "dmp_irreducible_p",
    "dmp_l1_norm",
    "dmp_l2_norm_squared",
    "dmp_lcm",
    "dmp_list_terms",
    "dmp_max_norm",
    "dmp_mul",
    "dmp_mul_ground",
    "dmp_mul_term",
    "dmp_neg",
    "dmp_normal",
    "dmp_permute",
    "dmp_pow",
    "dmp_primitive",
    "dmp_prs_resultant",
    "dmp_quo_ground",
    "dmp_raise",
    "dmp_resultant",
    "dmp_slice",
    "dmp_sqf_list",
    "dmp_sqf_list_include",
    "dmp_sqf_p",
    "dmp_sqf_part",
    "dmp_sqr",
    "dmp_sub",
    "dmp_subresultants",
    "dmp_swap",
    "dmp_to_dict",
    "dmp_to_tuple",
    "dmp_validate",
    "dmp_zz_factor",
    "dmp_zz_mignotte_bound",
];

pub(super) fn call_function(target: &str, args: Args) -> Result<Obj, Args> {
    let Some(rest) = target.strip_prefix("sympy.polys.") else {
        return Err(args);
    };
    let Some((module, name)) = rest.split_once('.') else {
        return Err(args);
    };
    if module == "galoistools" {
        return galois(name, args);
    }
    if !matches!(
        module,
        "densebasic" | "densearith" | "densetools" | "euclidtools" | "sqfreetools" | "factortools"
    ) {
        return Err(args);
    }
    if matches!(name, "dup_apply_pairs" | "dmp_apply_pairs") {
        return Ok(apply_pairs(name, args));
    }
    let is_domain = |o: &Obj| matches!(o, Obj::Domain(_));
    let at = if name.ends_with("_clear_denoms") {
        // (another one follows)
        args.pos.iter().position(is_domain)
    } else {
        args.pos.iter().rposition(is_domain)
    };
    let k = match at.map(|i| &args.pos[i]) {
        Some(Obj::Domain(k)) => k.clone(),
        // (`dup_degree(f)`: any domain is good)
        _ if name == "dup_degree" => match args.pos.first() {
            Some(Obj::List(f)) => f
                .borrow()
                .first()
                .and_then(own_domain)
                .map_or(Dom::ZZ, |c| c.0),
            _ => Dom::ZZ,
        },
        _ => Dom::ZZ,
    };
    let end = at.unwrap_or(args.pos.len());
    let (before, extra) = (&args.pos[..end], &args.pos[(end + 1).min(args.pos.len())..]);
    // (of dmp_convert)
    let pos = match before {
        [f, _, k0] => vec![f.clone(), k0.clone()],
        _ => vec![],
    };
    let src = |pos, u| Src {
        k: k.clone(),
        u,
        pos,
        extra,
        kw: &args.kw,
        ring: None,
        domain: at.is_some(),
    };
    let made = || {
        if let Some(n) = name.strip_prefix("dup_") {
            special(name, &src(before, 0), before).or_else(|| run(n, true, &src(before, 0)))
        } else if let Some(n) = name.strip_prefix("dmp_") {
            match (n, before.split_last()) {
                ("LC" | "TC", _) => run(n, true, &src(before, 0)),
                ("zz_wang_non_divisors", _) => run(n, false, &src(before, 0)),
                // f, u, K0, K1
                ("convert", Some((_, [_, u]))) if index(u).is_some_and(|u| !u.is_negative()) => {
                    special(name, &src(&pos, small(u) as usize), &pos)
                }
                ("ground", Some((u, [c]))) if small(u) == -1 => Some(if c.truthy() {
                    c.clone()
                } else {
                    Obj::list(vec![])
                }),
                ("validate", Some((_, [_, ..]))) => {
                    type_error("dmp_validate() takes from 1 to 2 positional arguments")
                }
                ("validate", _) | ("nest", _) => special(name, &src(before, 0), before),
                (_, Some((u, rest))) if let Some(u) = index(u).and_then(|u| u.as_i64()) => {
                    match usize::try_from(u) {
                        Ok(u) => special(name, &src(rest, u), rest)
                            .or_else(|| run(n, false, &src(rest, u))),
                        // no level: elements of the domain
                        Err(_) if u == -1 && matches!(n, "zeros" | "grounds") => {
                            let (c, n) = if n == "zeros" {
                                (elem(&k, k.zero()), rest.first())
                            } else {
                                (rest[0].clone(), rest.get(1))
                            };
                            n.map(|n| Obj::list(vec![c; small(n) as usize]))
                        }
                        Err(_) => None,
                    }
                }
                _ => None,
            }
        } else if name == "poly_LC" || name == "poly_TC" {
            run(&name[5..], true, &src(before, 0))
        } else {
            None
        }
    };
    let level = match (name, before) {
        ("dmp_convert", [_, u, ..]) => index(u),
        // (they do not know the level)
        ("dmp_validate" | "dmp_nest" | "dmp_LC" | "dmp_TC" | "poly_LC" | "poly_TC", _) => None,
        // (its first argument is a list of polynomials)
        ("dup_zz_diophantine" | "dmp_zz_diophantine", _) => return made().ok_or(args),
        (_, [.., u]) if name.starts_with("dmp_") => index(u),
        (_, [..]) => Some(Int::from(0)),
    };
    let level = level
        .and_then(|u| u.as_i64())
        .and_then(|u| usize::try_from(u).ok());
    match level.and_then(|u| misfit(before.first()?, u)) {
        // (these fail there in SymPy; other functions do not look at all of
        // the polynomial, or join its lists as Python does)
        Some(Misfit::TooDeep) if FAIL_TOO_DEEP.contains(&name) => {
            type_error("unsupported operand type(s): 'list' and 'int'")
        }
        Some(Misfit::TooShallow) if FAIL_TOO_SHALLOW.contains(&name) => {
            type_error("'int' object is not subscriptable")
        }
        None => made().ok_or(args),
        // (it counts the lists, whatever they hold)
        Some(Misfit::TooDeep) if name == "dmp_degree_in" => made().ok_or(args),
        Some(Misfit::Empty) if !EMPTY.contains(&name) => made().ok_or(args),
        Some(_) => not_ported("a dense polynomial of another level"),
    }
}

/// How a list is no dense polynomial of a level.
#[derive(Clone, Copy, PartialEq)]
enum Misfit {
    /// It has lists where the coefficients should be.
    TooDeep,
    /// It has coefficients where lists should be.
    TooShallow,
    /// It has an empty list above the level of the coefficients.
    Empty,
    Mixed,
}

/// Whether, and how, the list `f` is no dense polynomial of level `u`.
fn misfit(f: &Obj, u: usize) -> Option<Misfit> {
    let Obj::List(f) = f else { return None };
    let f = f.borrow();
    if u > 0 && f.is_empty() {
        return Some(Misfit::Empty);
    }
    let one = |c: &Obj| match (c, u) {
        (Obj::List(_), 0) => Some(Misfit::TooDeep),
        (_, 0) => None,
        (Obj::List(_), _) => misfit(c, u - 1),
        _ => Some(Misfit::TooShallow),
    };
    f.iter()
        .filter_map(one)
        .reduce(|a, b| if a == b { a } else { Misfit::Mixed })
}

fn dict(v: Vec<(Obj, Obj)>) -> Obj {
    Obj::Dict(Rc::new(RefCell::new(v.into())))
}

/// The coefficients of a dense polynomial that are not zero, from the lowest
/// monomial on.
fn to_dict(f: &Obj, u: usize, m: &mut Vec<i64>, add: &mut dyn FnMut(&[i64], &Obj)) {
    // (a tuple is what `IPolys.gf_monic` passes on by mistake)
    let Some(f) = items(f).filter(|_| matches!(f, Obj::List(_) | Obj::Tuple(_))) else {
        type_error("a dense polynomial expected");
    };
    for (n, c) in f.iter().rev().enumerate() {
        m.push(n as i64);
        if u > 0 {
            to_dict(c, u - 1, m, add);
        } else if c.truthy() {
            add(m, c);
        }
        m.pop();
    }
}

/// Functions whose arguments are no polynomials over the domain.
fn special(name: &str, x: &Src, pos: &[Obj]) -> Option<Obj> {
    let (k, u) = (&x.k, x.u);
    let list_of = |f: Dmp| plain(k, El::List(f));
    // the coefficients converted with `h`, then stripped
    let mapped = |h: &dyn Fn(&Obj) -> El| {
        fn walk(o: &Obj, u: usize, h: &dyn Fn(&Obj) -> El) -> El {
            let down = |c: &Obj| if u == 0 { h(c) } else { walk(c, u - 1, h) };
            match items(o) {
                Some(l) => El::List(db::dmp_strip(l.iter().map(down).collect(), u)),
                None => type_error(format!("'{}' object is not iterable", type_name(o))),
            }
        }
        list_of(list(walk(x.arg(0), u, h)))
    };
    Some(match name {
        "dup_normal" | "dmp_normal" => mapped(&|o| {
            // K.normal is K.dtype
            ground(k, &super::polyobj::call_domain(k, std::slice::from_ref(o)))
        }),
        "dup_convert" | "dmp_convert" => {
            // f, [u,] K0, K1: K1 is the last domain
            let Some(Obj::Domain(k0)) = pos.last() else {
                // (the level was taken for dmp_convert)
                return None;
            };
            let same = k0 == k;
            if same {
                return Some(x.arg(0).clone());
            }
            mapped(&|o| k.convert_from(&ground(k0, o), k0))
        }
        "dup_from_sympy" | "dmp_from_sympy" => mapped(&|o| match o {
            Obj::Expr(e) => crate::polys::domains::from_sympy(k, e),
            _ => not_ported("from_sympy of this object"),
        }),
        "dup_strip" | "dmp_strip" => {
            // no domain is given: the coefficients stay as they are
            let strip = |o: &Obj| {
                let zero = |o: &Obj, u: usize| {
                    let mut o = o.clone();
                    for _ in 0..u {
                        let Some(v) = items(&o).filter(|v| v.len() == 1) else {
                            return items(&o).is_some_and(|v| v.is_empty());
                        };
                        o = v[0].clone();
                    }
                    match items(&o) {
                        Some(v) => v.is_empty(),
                        None => !o.truthy(),
                    }
                };
                let Some(v) = items(o) else { return o.clone() };
                if u == 0 {
                    let at = v.iter().position(Obj::truthy).unwrap_or(v.len());
                    return Obj::list(v[at..].to_vec());
                }
                match v.iter().position(|o| !zero(o, u - 1)) {
                    Some(at) => Obj::list(v[at..].to_vec()),
                    None => {
                        let mut z = Obj::list(vec![]);
                        for _ in 0..u {
                            z = Obj::list(vec![z]);
                        }
                        z
                    }
                }
            };
            strip(x.arg(0))
        }
        "dmp_validate" => {
            let (f, u) = db::dmp_validate(x.p(0));
            Obj::tuple(vec![list_of(f), Obj::Int(Int::from(u as i64))])
        }
        "dmp_nest" => {
            let (f, l) = (nested(k, x.arg(0)), x.n(1));
            list_of(db::dmp_nest(f, l))
        }
        "dmp_ground" => {
            let mut o = x.arg(0).clone();
            if !o.truthy() {
                return Some(list_of(db::dmp_zero(u)));
            }
            for _ in 0..=u {
                o = Obj::list(vec![o]);
            }
            o
        }
        "dmp_grounds" => {
            let (c, n) = (x.arg(0), x.n(1));
            // (level u - 1 of dmp_ground)
            let mut o = c.clone();
            if n > 0 && !c.truthy() {
                return Some(Obj::list(vec![list_of(db::dmp_zero(u)); n]));
            }
            for _ in 0..=u {
                o = Obj::list(vec![o]);
            }
            Obj::list(vec![o; n])
        }
        "dup_to_tuple" | "dmp_to_tuple" => {
            fn walk(o: &Obj, u: usize) -> Obj {
                let v = items(o).unwrap_or_else(|| {
                    type_error(format!("'{}' object is not iterable", type_name(o)))
                });
                Obj::tuple(match u {
                    0 => v,
                    _ => v.iter().map(|c| walk(c, u - 1)).collect(),
                })
            }
            walk(x.arg(0), u)
        }
        "dmp_alg_inject" if matches!(k, Dom::Alg(_)) => {
            let (f, v, k) = dt::dmp_alg_inject(&x.p(0), u, k);
            let v = Obj::Int(Int::from(v as i64));
            Obj::tuple(vec![plain(&k, El::List(f)), v, Obj::Domain(k)])
        }
        "dmp_ground_p" => {
            let f = x.p(0);
            let c = match x.arg(1) {
                Obj::None => None,
                o => Some(ground(k, o)),
            };
            Obj::Bool(db::dmp_ground_p(&f, c.as_ref(), u))
        }
        "dup_from_raw_dict" => {
            let Obj::Dict(d) = x.arg(0) else { return None };
            let d = d
                .borrow()
                .iter()
                .map(|(m, c)| (small(m), ground(k, c)))
                .collect();
            list_of(db::dup_from_raw_dict(&d, k))
        }
        "dup_from_dict" | "dmp_from_dict" => {
            let Obj::Dict(d) = x.arg(0) else { return None };
            let d = d
                .borrow()
                .iter()
                .map(|(m, c)| (monom(m), ground(k, c)))
                .collect::<rsympy_poly::densebasic::Terms>();
            if d.keys().any(|m| m.len() != u + 1) {
                not_ported("monomials of another length than the level");
            }
            list_of(db::dmp_from_dict(&d, u, k))
        }
        "dup_to_raw_dict" | "dup_to_dict" | "dmp_to_dict" => {
            // (the coefficients stay as they are)
            let zero = match x.kw {
                [] => x.extra.first().is_some_and(Obj::truthy),
                [(name, v)] if name == "zero" && x.extra.is_empty() => v.truthy(),
                _ => return None,
            };
            let raw = name == "dup_to_raw_dict";
            let monomial = |m: &[i64]| {
                if raw {
                    Obj::Int(m[0].into())
                } else {
                    monom_obj(m)
                }
            };
            let mut d = vec![];
            to_dict(x.arg(0), u, &mut vec![], &mut |m, c| {
                d.push((monomial(m), c.clone()));
            });
            if d.is_empty() && zero && db::dmp_zero_p(&x.shape(0), u) {
                if !x.domain {
                    return None;
                }
                d.push((monomial(&vec![0; u + 1]), elem(k, k.zero())));
            }
            dict(d)
        }
        "dmp_inject" => {
            if !matches!(k, Dom::Poly(_) | Dom::Frac(_)) {
                raise(ErrorKind::AttributeError, "no attribute 'ngens'");
            }
            let (f, v) = db::dmp_inject(&x.p(0), u, k, x.flag("front", false));
            Obj::tuple(vec![
                plain(&k.dom(), El::List(f)),
                Obj::Int(Int::from(v as i64)),
            ])
        }
        "dmp_eject" => {
            let ground_ring = k.dom();
            if matches!(k, Dom::Poly(r) | Dom::Frac(r) if r.ngens() > u) {
                not_ported("dmp_eject of all the variables");
            }
            let f = list(nested(&ground_ring, x.arg(0)));
            list_of(db::dmp_eject(&f, u, k, x.flag("front", false)))
        }
        _ => return None,
    })
}

/// `int(q)`: towards zero.
pub(super) fn truncated(q: &rsympy_num::Rational) -> Int {
    let a = (q.numer().abs()).floor_div(q.denom()).expect("not zero");
    if q.numer().is_negative() { -a } else { a }
}

fn ints(o: &Obj) -> Vec<Int> {
    items(o)
        .unwrap_or_else(|| not_ported("this argument of a gf_ function"))
        .iter()
        .map(|o| index(o).unwrap_or_else(|| not_ported("this argument of a gf_ function")))
        .collect()
}

/// An integer, also as an element of a finite field.
fn whole(c: &Obj) -> Option<Int> {
    index(c).or_else(|| {
        let int = super::dispatch::object("builtins.int", true);
        matches!(c, Obj::Elem(_))
            .then(|| super::dispatch::call(&int, vec![c.clone()], vec![]))
            .and_then(|c| index(&c))
    })
}

/// `galoistools`.
fn galois(name: &str, args: Args) -> Result<Obj, Args> {
    let at = args.pos.iter().rposition(|o| matches!(o, Obj::Domain(_)));
    match at.map(|i| &args.pos[i]) {
        None | Some(Obj::Domain(Dom::ZZ)) => {}
        _ => return Err(args),
    }
    let end = at.unwrap_or(args.pos.len());
    let (x, extra) = (&args.pos[..end], &args.pos[(end + 1).min(args.pos.len())..]);
    let n = x.len();
    let get = |i: usize| -> &Obj {
        x.get(i)
            .unwrap_or_else(|| type_error("missing a required positional argument"))
    };
    let f = |i: usize| ints(get(i));
    let int = |i: usize| index(get(i)).unwrap_or_else(|| not_ported("this argument"));
    let i = |i: usize| small(get(i));
    let fs = |i: usize| -> Vec<Vec<Int>> {
        items(get(i))
            .unwrap_or_else(|| not_ported("this argument"))
            .iter()
            .map(ints)
            .collect()
    };
    let one = |v: Vec<Int>| Obj::list(v.into_iter().map(Obj::Int).collect());
    let many = |v: Vec<Vec<Int>>| Obj::list(v.into_iter().map(one).collect());
    let small_int = |i: i64| {
        if i == NINF {
            Obj::Float(f64::NEG_INFINITY)
        } else {
            Obj::Int(Int::from(i))
        }
    };
    let factors = |v: Vec<(Vec<Int>, i64)>| {
        Obj::list(
            v.into_iter()
                .map(|(f, k)| Obj::tuple(vec![one(f), small_int(k)]))
                .collect(),
        )
    };
    let two = |(a, b)| Obj::tuple(vec![one(a), one(b)]);
    let three = |(a, b, c)| Obj::tuple(vec![one(a), one(b), one(c)]);
    let plain_call = args.kw.is_empty() && extra.is_empty();
    // the `symmetric` of a function of f and p
    let symmetric = match (n, &args.kw[..]) {
        _ if !name.starts_with("gf_to_") => None,
        (2, []) => Some(true),
        (2, [(k, v)]) if k == "symmetric" => Some(v.truthy()),
        (3, []) => Some(x[2].truthy()),
        _ => None,
    };
    let last = || int(n.wrapping_sub(1));
    let b = Obj::Bool;
    Ok(match name {
        "gf_factor_sqf" => {
            let method = args
                .kw
                .iter()
                .find(|(k, _)| k == "method")
                .map(|(_, v)| v)
                .or(extra.first());
            let method = match method {
                Some(Obj::Str(s)) => Some(s.to_string()),
                None | Some(Obj::None) => None,
                _ => return Err(args),
            };
            let (c, v) = gf::gf_factor_sqf(&f(0), &last(), method.as_deref());
            Obj::tuple(vec![Obj::Int(c), many(v)])
        }
        "gf_sqf_list" => {
            let all = args
                .kw
                .iter()
                .find(|(k, _)| k == "all")
                .map(|(_, v)| v)
                .or(extra.first())
                .is_some_and(Obj::truthy);
            let (c, v) = gf::gf_sqf_list(&f(0), &last(), all);
            Obj::tuple(vec![Obj::Int(c), factors(v)])
        }
        _ if !plain_call && symmetric.is_none() => return Err(args),
        "gf_crt" => Obj::Int(gf::gf_crt(&f(0), &f(1))),
        "gf_crt1" => {
            let (p, e, s) = gf::gf_crt1(&f(0));
            Obj::tuple(vec![Obj::Int(p), one(e), one(s)])
        }
        "gf_crt2" => Obj::Int(gf::gf_crt2(&f(0), &f(1), &int(2), &f(3), &f(4))),
        "gf_int" => Obj::Int(gf::gf_int(&int(0), &int(1))),
        "gf_degree" => small_int(gf::gf_degree(&f(0))),
        "gf_LC" => Obj::Int(f(0).first().cloned().unwrap_or_default()),
        "gf_TC" => Obj::Int(f(0).last().cloned().unwrap_or_default()),
        "gf_strip" if n + usize::from(at.is_some()) != 1 => type_error(format!(
            "gf_strip() takes 1 positional argument but {} were given",
            n + usize::from(at.is_some())
        )),
        "gf_edf_shoup" | "gf_edf_zassenhaus" if n == 2 => type_error(format!(
            "{name}() missing 1 required positional argument: 'K'"
        )),
        "gf_strip" => one(gf::gf_strip(f(0))),
        "gf_trunc" | "gf_normal" | "gf_from_int_poly" => one(gf::gf_trunc(&f(0), &int(1))),
        "gf_to_int_poly" if symmetric == Some(true) => one(gf::gf_to_int_poly(&f(0), &int(1))),
        "gf_to_int_poly" if symmetric == Some(false) => one(f(0)),
        "gf_from_dict" => {
            // (a PolyElement is a dict)
            let d = match get(0) {
                Obj::Dict(d) => d.clone(),
                f @ Obj::Elem(_) => {
                    let dict = super::dispatch::object("builtins.dict", true);
                    match super::dispatch::call(&dict, vec![f.clone()], vec![]) {
                        Obj::Dict(d) => d,
                        _ => return Err(args),
                    }
                }
                _ => return Err(args),
            };
            let mut top = i64::MIN;
            let d: Vec<(i64, Int)> = d
                .borrow()
                .iter()
                .map(|(m, c)| {
                    let m = monom(m)[0];
                    top = top.max(m);
                    (
                        m,
                        whole(c).unwrap_or_else(|| not_ported("this coefficient")),
                    )
                })
                .collect();
            if top == i64::MIN {
                raise(ErrorKind::ValueError, "max() iterable argument is empty");
            }
            // (SymPy reads the degrees from max(f) down to 0)
            let mut v = vec![Int::from(0); (top + 1).max(0) as usize];
            for (m, c) in d {
                if m >= 0 {
                    v[(top - m) as usize] = c;
                }
            }
            one(gf::gf_trunc(&v, &int(1)))
        }
        "gf_to_dict" if let Some(symmetric) = symmetric => {
            let (f, p) = (f(0), int(1));
            let deg = f.len() as i64 - 1;
            dict(
                (0..=deg)
                    .filter_map(|k| {
                        let a = &f[(deg - k) as usize];
                        let a = if symmetric {
                            gf::gf_int(a, &p)
                        } else {
                            a.clone()
                        };
                        (!a.is_zero()).then(|| (small_int(k), Obj::Int(a)))
                    })
                    .collect(),
            )
        }
        "gf_neg" => one(gf::gf_neg(&f(0), &last())),
        "gf_add_ground" => one(gf::gf_add_ground(&f(0), &int(1), &last())),
        "gf_sub_ground" => one(gf::gf_sub_ground(&f(0), &int(1), &last())),
        "gf_mul_ground" => one(gf::gf_mul_ground(&f(0), &int(1), &last())),
        "gf_quo_ground" => one(gf::gf_quo_ground(&f(0), &int(1), &last())),
        "gf_add" => one(gf::gf_add(&f(0), &f(1), &last())),
        "gf_sub" => one(gf::gf_sub(&f(0), &f(1), &last())),
        "gf_mul" => one(gf::gf_mul(&f(0), &f(1), &last())),
        "gf_sqr" => one(gf::gf_sqr(&f(0), &last())),
        "gf_add_mul" => one(gf::gf_add_mul(&f(0), &f(1), &f(2), &last())),
        "gf_sub_mul" => one(gf::gf_sub_mul(&f(0), &f(1), &f(2), &last())),
        "gf_expand" => {
            let (lc, list) = match get(0) {
                Obj::Tuple(t) if t.len() == 2 => (
                    index(&t[0]).unwrap_or_else(|| not_ported("this argument")),
                    t[1].clone(),
                ),
                o => (Int::from(1), o.clone()),
            };
            let v: Vec<(Vec<Int>, i64)> = items(&list)
                .unwrap_or_else(|| not_ported("this argument"))
                .iter()
                .map(|o| match items(o).as_deref() {
                    Some([f, k]) => (ints(f), small(k)),
                    _ => not_ported("this argument"),
                })
                .collect();
            one(gf::gf_expand(&lc, &v, &last()))
        }
        "gf_div" => two(gf::gf_div(&f(0), &f(1), &last())),
        "gf_rem" => one(gf::gf_rem(&f(0), &f(1), &last())),
        "gf_quo" => one(gf::gf_quo(&f(0), &f(1), &last())),
        "gf_exquo" => one(gf::gf_exquo(&f(0), &f(1), &last())),
        "gf_lshift" if i(1) >= 0 => one(gf::gf_lshift(&f(0), i(1) as usize)),
        "gf_rshift" if i(1) >= 0 => two(gf::gf_rshift(&f(0), i(1) as usize)),
        "gf_pow" => one(gf::gf_pow(&f(0), i(1), &last())),
        "gf_pow_mod" => one(gf::gf_pow_mod(&f(0), &int(1), &f(2), &last())),
        "gf_frobenius_monomial_base" => many(gf::gf_frobenius_monomial_base(&f(0), &last())),
        "gf_frobenius_map" => one(gf::gf_frobenius_map(&f(0), &f(1), &fs(2), &last())),
        "gf_gcd" => one(gf::gf_gcd(&f(0), &f(1), &last())),
        "gf_lcm" => one(gf::gf_lcm(&f(0), &f(1), &last())),
        "gf_cofactors" => three(gf::gf_cofactors(&f(0), &f(1), &last())),
        "gf_gcdex" => three(gf::gf_gcdex(&f(0), &f(1), &last())),
        "gf_monic" => {
            let (c, f) = gf::gf_monic(&f(0), &last());
            Obj::tuple(vec![Obj::Int(c), one(f)])
        }
        "gf_diff" => one(gf::gf_diff(&f(0), &last())),
        "gf_eval" => Obj::Int(gf::gf_eval(&f(0), &int(1), &last())),
        "gf_multi_eval" => {
            let (g, p) = (f(0), last());
            one(f(1).iter().map(|a| gf::gf_eval(&g, a, &p)).collect())
        }
        "gf_compose" => one(gf::gf_compose(&f(0), &f(1), &last())),
        "gf_compose_mod" => one(gf::gf_compose_mod(&f(0), &f(1), &f(2), &last())),
        "gf_trace_map" => two(gf::gf_trace_map(&f(0), &f(1), &f(2), i(3), &f(4), &last())),
        "gf_random" => one(gf::gf_random(i(0), &last())),
        "gf_irreducible" => one(gf::gf_irreducible(i(0), &last())),
        "gf_irred_p_ben_or" => b(gf::gf_irred_p_ben_or(&f(0), &last())),
        "gf_irred_p_rabin" => b(gf::gf_irred_p_rabin(&f(0), &last())),
        "gf_irreducible_p" => b(gf::gf_irreducible_p(&f(0), &last())),
        "gf_sqf_p" => b(gf::gf_sqf_p(&f(0), &last())),
        "gf_sqf_part" => one(gf::gf_sqf_part(&f(0), &last())),
        "gf_Qmatrix" => many(gf::gf_qmatrix(&f(0), &last())),
        "gf_Qbasis" => many(gf::gf_qbasis(&fs(0), &last())),
        "gf_berlekamp" => many(gf::gf_berlekamp(&f(0), &last())),
        "gf_ddf_zassenhaus" => factors(gf::gf_ddf_zassenhaus(&f(0), &last())),
        "gf_edf_shoup" if i(1) < 1 && gf::gf_degree(&f(0)) > 0 => {
            not_ported("factors of a degree below 1")
        }
        // (SymPy recurses without end on one that is not monic over GF(p))
        "gf_edf_shoup"
            if f(0).first().is_some_and(|c| *c != Int::ONE)
                || f(0).iter().any(|c| *c < Int::ZERO || *c >= last()) =>
        {
            not_ported("equal degree factors of a polynomial that is not monic over GF(p)")
        }
        "gf_edf_zassenhaus" => many(gf::gf_edf_zassenhaus(&f(0), i(1), &last())),
        "gf_ddf_shoup" => factors(gf::gf_ddf_shoup(&f(0), &last())),
        "gf_edf_shoup" => many(gf::gf_edf_shoup(&f(0), i(1), &last())),
        "gf_zassenhaus" => many(gf::gf_zassenhaus(&f(0), &last())),
        "gf_shoup" => many(gf::gf_shoup(&f(0), &last())),
        "gf_factor" => {
            let (c, v) = gf::gf_factor(&f(0), &last());
            Obj::tuple(vec![Obj::Int(c), factors(v)])
        }
        "gf_value" => Obj::Int(gf::gf_value(&f(0), &int(1))),
        _ => return Err(args),
    })
}
