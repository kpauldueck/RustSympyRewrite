//! Differential tests against SymPy: replays `oracle/diff/poly_dense.json`
//! (written by `oracle/gen_diff_polys_dense.py`).
//!
//! `POLYS_VECTORS=file` replays other vectors, `RSYMPY_DIFF_ALL=1` lists
//! every failure.

use std::cmp::Ordering;
use std::path::PathBuf;
use std::sync::Arc;

use rsympy_num::{Int, Rational};
use rsympy_poly::densebasic::{self as db, NINF, Terms};
use rsympy_poly::domain::AlgField;
use rsympy_poly::el::Name;
use rsympy_poly::error::{Kind, catch, raise};
use rsympy_poly::rings::Value as Eval;
use rsympy_poly::{
    Dmp, Dom, El, ExBin, ExOps, FracElem, Obj, Order, PolyElem, PolyRing, Sign, densearith as da,
    densetools as dt, euclidtools as et, factortools as ft, galoistools as gf, sqfreetools as sq,
};
use serde_json::{Value, json};

/// There are no expressions here.
struct NoOps;

fn no_ops() -> ! {
    raise(Kind::NotPortedYet, "expressions")
}

impl ExOps for NoOps {
    fn algebraic_field(&self, _: &[Obj]) -> Dom {
        unimplemented!("fields of several extensions need expressions")
    }

    fn integer(&self, _: &Int) -> Obj {
        no_ops()
    }
    fn binary(&self, _: bool, _: ExBin, _: &Obj, _: &Obj) -> Obj {
        no_ops()
    }
    fn neg(&self, _: bool, _: &Obj) -> Obj {
        no_ops()
    }
    fn abs(&self, _: bool, _: &Obj) -> Obj {
        no_ops()
    }
    fn pow(&self, _: bool, _: &Obj, _: i64) -> Obj {
        no_ops()
    }
    fn sign(&self, _: bool, _: Sign, _: &Obj) -> bool {
        no_ops()
    }
    fn numer_denom(&self, _: &Obj) -> (Obj, Obj) {
        no_ops()
    }
    fn cmp(&self, _: bool, _: &Obj, _: &Obj) -> Ordering {
        no_ops()
    }
    fn to_sympy(&self, _: &Dom, _: &El) -> Obj {
        no_ops()
    }
    fn from_sympy(&self, _: &Dom, _: &Obj) -> El {
        no_ops()
    }
}

fn names(s: &str) -> Vec<Obj> {
    s.split(',').map(|s| Obj::new(Name(s.into()))).collect()
}

fn alg(name: &str, modulus: &[i64]) -> Dom {
    let ext = names(name).remove(0);
    let q = |n: &i64| El::Rat(Rational::from_int(Int::from(*n)));
    Dom::Alg(Arc::new(AlgField {
        ops: &NoOps,
        orig_ext: vec![ext.clone()],
        ext,
        alias: None,
        modulus: modulus.iter().map(q).collect(),
        given: None,
        powers: Default::default(),
    }))
}

fn dom(s: &str) -> Dom {
    let gf = |p: i64, symmetric| Dom::gf(Int::from(p), symmetric);
    match s {
        "ZZ" => Dom::ZZ,
        "QQ" => Dom::QQ,
        "GF2" => gf(2, true),
        "GF5" => gf(5, true),
        "GF7u" => gf(7, false),
        "ZZ_I" => Dom::ZZI,
        "QQ_I" => Dom::QQI,
        "RR" => Dom::RR(53),
        "CC" => Dom::CC(53),
        "QQ<sqrt2>" => alg("sqrt(2)", &[1, 0, -2]),
        "QQ<cbrt2>" => alg("2**(1/3)", &[1, 0, 0, -2]),
        _ => {
            let at = s.rfind(['[', '(']).expect("a composite domain");
            let (k, gens) = (dom(&s[..at]), names(&s[at + 1..s.len() - 1]));
            if s.ends_with(']') {
                k.poly_ring(gens, Order::Lex)
            } else {
                k.frac_field(gens, Order::Lex)
            }
        }
    }
}

fn num(s: &str) -> Int {
    s.parse().unwrap_or_else(|_| panic!("an integer: {s:?}"))
}

fn rat(s: &str) -> Rational {
    let (p, q) = s.split_once('/').expect("a fraction");
    Rational::new(num(p), num(q)).expect("not zero")
}

fn mpf(v: &[&str]) -> rsympy_mpf::Mpf {
    let n = num(v[1]);
    let n = if v[0] == "1" { -n } else { n };
    rsympy_mpf::from_man_exp(
        &n,
        v[2].parse::<i64>().expect("an exponent"),
        100,
        rsympy_mpf::Rnd::Nearest,
    )
}

/// Splits at `c` outside brackets.
fn split(s: &str, c: char) -> Vec<&str> {
    let (mut depth, mut from, mut out) = (0, 0, vec![]);
    for (i, b) in s.char_indices() {
        match b {
            '(' | '{' => depth += 1,
            ')' | '}' => depth -= 1,
            _ if b == c && depth == 0 => {
                out.push(&s[from..i]);
                from = i + 1;
            }
            _ => {}
        }
    }
    out.push(&s[from..]);
    out
}

fn poly_elem(r: &Arc<PolyRing>, s: &str) -> PolyElem {
    let s = &s[1..s.len() - 1];
    let mut d = Terms::new();
    if !s.is_empty() {
        for t in split(s, ';') {
            let (m, c) = t.split_once(':').expect("a term");
            let m = m.split(',').map(|e| e.parse().expect("an exponent"));
            d.insert(m.collect(), el(&r.domain, c));
        }
    }
    r.raw(d)
}

fn frac_elem(r: &Arc<PolyRing>, s: &str) -> FracElem {
    let v = split(s, '/');
    let part = |s: &str| poly_elem(r, &s[1..s.len() - 1]);
    FracElem::new_raw(r, part(v[0]), part(v[1]))
}

fn el(k: &Dom, s: &str) -> El {
    match k {
        Dom::ZZ => El::Int(num(s)),
        Dom::QQ => El::Rat(rat(s)),
        Dom::FF(_) => El::Ff(num(s)),
        Dom::ZZI => {
            let (x, y) = s.split_once('|').expect("two parts");
            El::GaussZ(Box::new((num(x), num(y))))
        }
        Dom::QQI => {
            let (x, y) = s.split_once('|').expect("two parts");
            El::GaussQ(Box::new((rat(x), rat(y))))
        }
        Dom::RR(_) => El::Real(mpf(&s.split(' ').collect::<Vec<_>>())),
        Dom::CC(_) => {
            let v: Vec<&str> = s.split(' ').collect();
            El::Cplx(Box::new((mpf(&v[..4]), mpf(&v[4..]))))
        }
        Dom::Alg(_) => {
            let v = s[2..].split(',').filter(|s| !s.is_empty());
            El::Alg(v.map(|s| El::Rat(rat(s))).collect())
        }
        Dom::Poly(r) => El::Poly(Box::new(poly_elem(r, s))),
        Dom::Frac(r) => El::Frac(Box::new(frac_elem(r, s))),
        _ => unreachable!("no expressions here"),
    }
}

fn mpf_text(x: &rsympy_mpf::Mpf) -> String {
    format!("{} {} {} {}", x.sign, x.man, x.exp, x.bc)
}

fn poly_text(p: &PolyElem) -> String {
    let terms: Vec<String> =
        p.d.iter()
            .map(|(m, c)| {
                let m: Vec<String> = m.iter().map(i64::to_string).collect();
                format!("{}:{}", m.join(","), text(c))
            })
            .collect();
    format!("{{{}}}", terms.join(";"))
}

fn frac_text(f: &FracElem) -> String {
    format!("({})/({})", poly_text(&f.numer), poly_text(&f.denom))
}

fn text(c: &El) -> String {
    let q = |q: &Rational| format!("{}/{}", q.numer(), q.denom());
    match c {
        El::Int(n) | El::Ff(n) => n.to_string(),
        El::Rat(r) => q(r),
        El::GaussZ(z) => format!("{}|{}", z.0, z.1),
        El::GaussQ(z) => format!("{}|{}", q(&z.0), q(&z.1)),
        El::Real(x) => mpf_text(x),
        El::Cplx(z) => format!("{} {}", mpf_text(&z.0), mpf_text(&z.1)),
        El::Alg(v) => {
            let v: Vec<String> = v.iter().map(text).collect();
            format!("a:{}", v.join(","))
        }
        El::Poly(p) => poly_text(p),
        El::Frac(f) => frac_text(f),
        El::Ex(_) | El::Ext(_) | El::List(_) => unreachable!("no element"),
    }
}

/// Values as the generator writes them.
trait Enc {
    fn enc(&self) -> Value;
}
impl Enc for El {
    fn enc(&self) -> Value {
        match self {
            El::List(v) => v.enc(),
            c => json!(text(c)),
        }
    }
}
impl Enc for i64 {
    fn enc(&self) -> Value {
        json!(if *self == NINF {
            "-oo".to_string()
        } else {
            self.to_string()
        })
    }
}
impl Enc for usize {
    fn enc(&self) -> Value {
        (*self as i64).enc()
    }
}
impl Enc for Int {
    fn enc(&self) -> Value {
        json!(self.to_string())
    }
}
impl Enc for bool {
    fn enc(&self) -> Value {
        json!(self)
    }
}
impl Enc for PolyElem {
    fn enc(&self) -> Value {
        json!(poly_text(self))
    }
}
impl Enc for FracElem {
    fn enc(&self) -> Value {
        json!(frac_text(self))
    }
}
impl<T: Enc> Enc for Vec<T> {
    fn enc(&self) -> Value {
        Value::Array(self.iter().map(Enc::enc).collect())
    }
}
impl<T: Enc> Enc for Option<T> {
    fn enc(&self) -> Value {
        self.as_ref().map_or(Value::Null, Enc::enc)
    }
}
macro_rules! tuples {
    ($(($($t:ident $i:tt),*))*) => {$(
        impl<$($t: Enc),*> Enc for ($($t,)*) {
            fn enc(&self) -> Value {
                Value::Array(vec![$(self.$i.enc()),*])
            }
        }
    )*};
}
tuples!((A 0, B 1) (A 0, B 1, C 2) (A 0, B 1, C 2, D 3));

/// The arguments of one vector.
struct Args<'a> {
    k: Dom,
    u: usize,
    a: &'a [Value],
}

impl Args<'_> {
    fn dmp(&self, v: &Value) -> Dmp {
        let one = |v: &Value| match v {
            Value::String(s) => el(&self.k, s),
            v => El::List(self.dmp(v)),
        };
        v.as_array().expect("a list").iter().map(one).collect()
    }
    fn p(&self, i: usize) -> Dmp {
        self.dmp(&self.a[i])
    }
    fn c(&self, i: usize) -> El {
        match &self.a[i] {
            Value::String(s) => el(&self.k, s),
            v => El::List(self.dmp(v)),
        }
    }
    fn i(&self, i: usize) -> i64 {
        self.a[i].as_i64().expect("an integer")
    }
    fn n(&self, i: usize) -> usize {
        self.i(i) as usize
    }
    fn b(&self, i: usize) -> bool {
        self.a[i].as_bool().expect("a flag")
    }
    fn s(&self, i: usize) -> &str {
        self.a[i].as_str().expect("a string")
    }
    fn gf(&self, i: usize) -> Vec<Int> {
        let v = self.a[i].as_array().expect("a list");
        v.iter().map(|s| num(s.as_str().expect("text"))).collect()
    }
}

/// A result at level u - 1 is a list, at level 0 an element.
fn dense(name: &str, x: &Args) -> Value {
    let (k, u) = (&x.k, x.u);
    match name {
        "add" => da::dmp_add(&x.p(0), &x.p(1), u, k).enc(),
        "sub" => da::dmp_sub(&x.p(0), &x.p(1), u, k).enc(),
        "mul" => da::dmp_mul(&x.p(0), &x.p(1), u, k).enc(),
        "sqr" => da::dmp_sqr(&x.p(0), u, k).enc(),
        "neg" => da::dmp_neg(&x.p(0), u, k).enc(),
        "abs" => da::dmp_abs(&x.p(0), u, k).enc(),
        "add_mul" => da::dmp_add_mul(&x.p(0), &x.p(1), &x.p(2), u, k).enc(),
        "sub_mul" => da::dmp_sub_mul(&x.p(0), &x.p(1), &x.p(2), u, k).enc(),
        "add_term" => da::dmp_add_term(&x.p(0), &x.c(1), x.n(2), u, k).enc(),
        "sub_term" => da::dmp_sub_term(&x.p(0), &x.c(1), x.n(2), u, k).enc(),
        "mul_term" => da::dmp_mul_term(&x.p(0), &x.c(1), x.n(2), u, k).enc(),
        "add_ground" => da::dmp_add_ground(&x.p(0), &x.c(1), u, k).enc(),
        "sub_ground" => da::dmp_sub_ground(&x.p(0), &x.c(1), u, k).enc(),
        "mul_ground" => da::dmp_mul_ground(&x.p(0), &x.c(1), u, k).enc(),
        "quo_ground" => da::dmp_quo_ground(&x.p(0), &x.c(1), u, k).enc(),
        "exquo_ground" => da::dmp_exquo_ground(&x.p(0), &x.c(1), u, k).enc(),
        "pow" => da::dmp_pow(&x.p(0), x.i(1), u, k).enc(),
        "pdiv" => da::dmp_pdiv(&x.p(0), &x.p(1), u, k).enc(),
        "prem" => da::dmp_prem(&x.p(0), &x.p(1), u, k).enc(),
        "pquo" => da::dmp_pquo(&x.p(0), &x.p(1), u, k).enc(),
        "pexquo" => da::dmp_pexquo(&x.p(0), &x.p(1), u, k).enc(),
        "div" => da::dmp_div(&x.p(0), &x.p(1), u, k).enc(),
        "rem" => da::dmp_rem(&x.p(0), &x.p(1), u, k).enc(),
        "quo" => da::dmp_quo(&x.p(0), &x.p(1), u, k).enc(),
        "exquo" => da::dmp_exquo(&x.p(0), &x.p(1), u, k).enc(),
        "max_norm" => da::dmp_max_norm(&x.p(0), u, k).enc(),
        "l1_norm" => da::dmp_l1_norm(&x.p(0), u, k).enc(),
        "l2_norm_squared" => da::dmp_l2_norm_squared(&x.p(0), u, k).enc(),
        "diff" => dt::dmp_diff(&x.p(0), x.i(1), u, k).enc(),
        "integrate" => dt::dmp_integrate(&x.p(0), x.i(1), u, k).enc(),
        "diff_in" => dt::dmp_diff_in(&x.p(0), x.i(1), x.n(2), u, k).enc(),
        "integrate_in" => dt::dmp_integrate_in(&x.p(0), x.i(1), x.n(2), u, k).enc(),
        "eval" => dt::dmp_eval_in(&x.p(0), &x.c(1), 0, u, k).enc(),
        "eval_in" => dt::dmp_eval_in(&x.p(0), &x.c(1), x.n(2), u, k).enc(),
        "ground_trunc" => dt::dmp_ground_trunc(&x.p(0), &x.c(1), u, k).enc(),
        "trunc" => dt::dmp_trunc(&x.p(0), x.c(1).list(), u, k).enc(),
        "ground_monic" => dt::dmp_ground_monic(&x.p(0), u, k).enc(),
        "ground_content" => dt::dmp_ground_content(&x.p(0), u, k).enc(),
        "ground_primitive" => dt::dmp_ground_primitive(&x.p(0), u, k).enc(),
        "ground_extract" => dt::dmp_ground_extract(&x.p(0), &x.p(1), u, k).enc(),
        "compose" => dt::dmp_compose(&x.p(0), &x.p(1), u, k).enc(),
        "degree_list" => db::dmp_degree_list(&x.p(0), u).enc(),
        "terms_gcd" if u == 0 => db::dup_terms_gcd(&x.p(0)).enc(),
        "terms_gcd" => db::dmp_terms_gcd(&x.p(0), u, k).enc(),
        "deflate" if u == 0 => db::dup_deflate(&x.p(0)).enc(),
        "deflate" => db::dmp_deflate(&x.p(0), u, k).enc(),
        "exclude" => db::dmp_exclude(&x.p(0), u, k).enc(),
        "list_terms" => db::dmp_list_terms(&x.p(0), u, k, None).enc(),
        "swap" => db::dmp_swap(&x.p(0), x.i(1), x.i(2), u, k).enc(),
        "ground_LC" => db::dmp_ground_lc(&x.p(0), u, k).enc(),
        "ground_TC" => db::dmp_ground_tc(&x.p(0), u, k).enc(),
        "true_LT" => db::dmp_true_lt(&x.p(0), u, k).enc(),
        "mirror" => dt::dup_mirror(&x.p(0), k).enc(),
        "scale" => dt::dup_scale(&x.p(0), &x.c(1), k).enc(),
        "shift" => dt::dup_shift(&x.p(0), &x.c(1), k).enc(),
        "transform" => dt::dup_transform(&x.p(0), &x.p(1), &x.p(2), k).enc(),
        "real_imag" => dt::dup_real_imag(&x.p(0), k).enc(),
        "sign_variations" => dt::dup_sign_variations(&x.p(0), k).enc(),
        "revert" => dt::dup_revert(&x.p(0), x.i(1), k).enc(),
        "reverse" => db::dup_reverse(&x.p(0)).enc(),
        "slice" => db::dup_slice(&x.p(0), x.n(1), x.n(2), k).enc(),
        "decompose" => dt::dup_decompose(&x.p(0), k).enc(),
        "clear_denoms" => dt::dmp_clear_denoms(&x.p(0), u, k, None, x.b(1)).enc(),
        "lift" => dt::dmp_lift(&x.p(0), u, k).enc(),
        "half_gcdex" => et::dmp_half_gcdex(&x.p(0), &x.p(1), u, k).enc(),
        "gcdex" => et::dmp_gcdex(&x.p(0), &x.p(1), u, k).enc(),
        "invert" => et::dmp_invert(&x.p(0), &x.p(1), u, k).enc(),
        "inner_gcd" => et::dmp_inner_gcd(&x.p(0), &x.p(1), u, k).enc(),
        "lcm" => et::dmp_lcm(&x.p(0), &x.p(1), u, k).enc(),
        "cancel" if x.b(2) => et::dmp_cancel_include(&x.p(0), &x.p(1), u, k).enc(),
        "cancel" => et::dmp_cancel(&x.p(0), &x.p(1), u, k).enc(),
        "resultant" => et::dmp_resultant(&x.p(0), &x.p(1), u, k).enc(),
        "subresultants" => et::dmp_subresultants(&x.p(0), &x.p(1), u, k).enc(),
        "discriminant" => et::dmp_discriminant(&x.p(0), u, k).enc(),
        "primitive" => et::dmp_primitive(&x.p(0), u, k).enc(),
        "zz_collins_resultant" => et::dmp_zz_collins_resultant(&x.p(0), &x.p(1), u).enc(),
        "qq_collins_resultant" => et::dmp_qq_collins_resultant(&x.p(0), &x.p(1), u, k).enc(),
        "primitive_prs" => et::dup_primitive_prs(&x.p(0), &x.p(1), k).enc(),
        "euclidean_prs" => et::dup_euclidean_prs(&x.p(0), &x.p(1), k).enc(),
        "sqf_p" if u == 0 => sq::dup_sqf_p(&x.p(0), k).enc(),
        "sqf_p" => sq::dmp_sqf_p(&x.p(0), u, k).enc(),
        "sqf_part" => sq::dmp_sqf_part(&x.p(0), u, k).enc(),
        "sqf_list" => sq::dmp_sqf_list(&x.p(0), u, k, x.b(1)).enc(),
        "sqf_list_include" => sq::dmp_sqf_list_include(&x.p(0), u, k, false).enc(),
        "gff_list" => sq::dup_gff_list(&x.p(0), k).enc(),
        "sqf_norm" => {
            let (s, g, r) = sq::dmp_sqf_norm(&x.p(0), u, k);
            // dup_sqf_norm has an integer, dmp_sqf_norm a list
            (s, g, r).enc()
        }
        "norm" => sq::dmp_norm(&x.p(0), u, k).enc(),
        "factor_list" => ft::dmp_factor_list(&x.p(0), u, k).enc(),
        "factor_list_include" => ft::dmp_factor_list_include(&x.p(0), u, k).enc(),
        "irreducible_p" => ft::dmp_irreducible_p(&x.p(0), u, k).enc(),
        "zz_mignotte_bound" => ft::dup_zz_mignotte_bound(&x.p(0)).enc(),
        "zz_cyclotomic_poly" => ft::dup_zz_cyclotomic_poly(&Int::from(x.i(0)), k).enc(),
        "cyclotomic_p" => ft::dup_cyclotomic_p(&x.p(0), k, false).enc(),
        "unify" => json!(k.unify(&dom(x.s(0))).name()),
        "convert" => {
            let k0 = dom(x.s(0));
            k.convert_from(&el(&k0, x.s(1)), &k0).enc()
        }
        _ => match name.split_once('.') {
            Some(("el", name)) => element(name, x),
            _ => galois(name, x),
        },
    }
}

fn element(name: &str, x: &Args) -> Value {
    let (k, a) = (&x.k, &x.c(0));
    let b = || x.c(1);
    match name {
        "add" => k.add(a, &b()).enc(),
        "sub" => k.sub(a, &b()).enc(),
        "mul" => k.mul(a, &b()).enc(),
        "truediv" => k.truediv(a, &b()).enc(),
        "quo" => k.quo(a, &b()).enc(),
        "rem" => k.rem(a, &b()).enc(),
        "div" => k.div(a, &b()).enc(),
        "exquo" => k.exquo(a, &b()).enc(),
        "gcd" => k.gcd(a, &b()).enc(),
        "lcm" => k.lcm(a, &b()).enc(),
        "cofactors" => k.cofactors(a, &b()).enc(),
        "gcdex" => k.gcdex(a, &b()).enc(),
        "invert" => k.invert(a, &b()).enc(),
        "pow" => k.pow(a, x.i(1)).enc(),
        "neg" => k.neg(a).enc(),
        "numer" => k.numer(a).enc(),
        "denom" => k.denom(a).enc(),
        "is_negative" => k.is_negative(a).enc(),
        "is_positive" => k.is_positive(a).enc(),
        "is_nonnegative" => k.is_nonnegative(a).enc(),
        "is_nonpositive" => k.is_nonpositive(a).enc(),
        "is_one" => k.is_one(a).enc(),
        "is_zero" => k.is_zero(a).enc(),
        "canonical_unit" => k.canonical_unit(a).enc(),
        "revert" => k.revert(a).enc(),
        "is_square" => k.is_square(a).enc(),
        "exsqrt" => k.exsqrt(a).enc(),
        "is_unit" => k.is_unit(a).enc(),
        _ => panic!("el.{name}"),
    }
}

fn galois(name: &str, x: &Args) -> Value {
    if name == "gf_crt" {
        return gf::gf_crt(&x.gf(0), &x.gf(1)).enc();
    }
    let p = &Int::from(x.i(0));
    let one = |v: Vec<Int>| v.enc();
    match name {
        "gf_add" => one(gf::gf_add(&x.gf(1), &x.gf(2), p)),
        "gf_sub" => one(gf::gf_sub(&x.gf(1), &x.gf(2), p)),
        "gf_mul" => one(gf::gf_mul(&x.gf(1), &x.gf(2), p)),
        "gf_div" => gf::gf_div(&x.gf(1), &x.gf(2), p).enc(),
        "gf_gcd" => one(gf::gf_gcd(&x.gf(1), &x.gf(2), p)),
        "gf_lcm" => one(gf::gf_lcm(&x.gf(1), &x.gf(2), p)),
        "gf_gcdex" => gf::gf_gcdex(&x.gf(1), &x.gf(2), p).enc(),
        "gf_cofactors" => gf::gf_cofactors(&x.gf(1), &x.gf(2), p).enc(),
        "gf_exquo" => one(gf::gf_exquo(&x.gf(1), &x.gf(2), p)),
        "gf_compose" => one(gf::gf_compose(&x.gf(1), &x.gf(2), p)),
        "gf_sqr" => one(gf::gf_sqr(&x.gf(1), p)),
        "gf_diff" => one(gf::gf_diff(&x.gf(1), p)),
        "gf_monic" => gf::gf_monic(&x.gf(1), p).enc(),
        "gf_sqf_p" => gf::gf_sqf_p(&x.gf(1), p).enc(),
        "gf_pow" => one(gf::gf_pow(&x.gf(1), x.i(2), p)),
        "gf_pow_mod" => one(gf::gf_pow_mod(&x.gf(1), &Int::from(x.i(2)), &x.gf(3), p)),
        "gf_compose_mod" => one(gf::gf_compose_mod(&x.gf(1), &x.gf(2), &x.gf(3), p)),
        "gf_irred_p_rabin" => gf::gf_irred_p_rabin(&x.gf(1), p).enc(),
        "gf_irred_p_ben_or" => gf::gf_irred_p_ben_or(&x.gf(1), p).enc(),
        "gf_factor" => gf::gf_factor(&x.gf(1), p).enc(),
        "gf_sqf_list" => gf::gf_sqf_list(&x.gf(1), p, false).enc(),
        "gf_sqf_part" => one(gf::gf_sqf_part(&x.gf(1), p)),
        "gf_factor_sqf" => gf::gf_factor_sqf(&x.gf(1), p, Some(x.s(2))).enc(),
        "gf_random" => one(gf::gf_random(x.i(1), p)),
        "gf_irreducible" => one(gf::gf_irreducible(x.i(1), p)),
        _ => panic!("{name}"),
    }
}

fn sparse(name: &str, k: &Dom, v: &Value, a: &[Value]) -> Value {
    let n = v["n"].as_u64().expect("a number") as usize;
    let gens = names(&"x,y,z"[..2 * n - 1]);
    let r = PolyRing::new(gens, k.clone(), Order::from_name(v["o"].as_str().unwrap()));
    let s = |i: usize| a[i].as_str().expect("text");
    let p = |i: usize| poly_elem(&r, s(i));
    let f = |i: usize| frac_elem(&r, s(i));
    // (an integer may stand for an element of ZZ)
    let c = |i: usize| match &a[i] {
        Value::Number(n) => El::Int(num(&n.to_string())),
        v => el(k, v.as_str().expect("text")),
    };
    let i = |i: usize| a[i].as_i64().expect("an integer");
    let g = |j: usize| i(j) as usize;
    match name {
        "add" => p(0).add(&p(1)).enc(),
        "sub" => p(0).sub(&p(1)).enc(),
        "mul" => p(0).mul(&p(1)).enc(),
        "pow" => p(0).pow(i(1)).enc(),
        "div" => p(0).div(&p(1)).enc(),
        "div_list" => p(0).div_list(&[p(1), p(2)]).enc(),
        "rem" => p(0).rem(&[p(1), p(2)]).enc(),
        "quo_ground" => p(0).quo_ground(&c(1)).enc(),
        "terms" => p(0).terms(None).enc(),
        "diff" => p(0).diff(g(1)).enc(),
        "evaluate" => match p(0).evaluate(g(1), &c(2)) {
            Eval::Poly(p) => p.enc(),
            Eval::Ground(c) => c.enc(),
        },
        "subs" => p(0).subs(g(1), &c(2)).enc(),
        "compose" => p(0).compose(&[(g(1), p(2))]).enc(),
        "primitive" => p(0).primitive().enc(),
        "cofactors" => p(0).cofactors(&p(1)).enc(),
        "cancel" => p(0).cancel(&p(1)).enc(),
        "lcm" => p(0).lcm(&p(1)).enc(),
        "prem" => p(0).prem(&p(1), g(2)).enc(),
        "symmetrize" => {
            let (s, r, _) = p(0).symmetrize();
            (s, r).enc()
        }
        "fadd" => f(0).add(&f(1)).enc(),
        "fsub" => f(0).sub(&f(1)).enc(),
        "fmul" => f(0).mul(&f(1)).enc(),
        "fdiv" => f(0).div(&f(1)).enc(),
        "fpow" => f(0).pow(i(1)).enc(),
        "fdiff" => f(0).diff(g(1)).enc(),
        _ => panic!("ring.{name}"),
    }
}

fn run(v: &Value) -> Result<Value, String> {
    let name = v["f"].as_str().expect("a name");
    let k = dom(v["k"].as_str().expect("a domain"));
    let a = v["a"].as_array().expect("arguments");
    rsympy_ntheory::reset_nt();
    let call = || match name.strip_prefix("ring.") {
        Some(name) => sparse(name, &k, v, a),
        None => {
            let u = v["u"].as_u64().unwrap_or(0) as usize;
            dense(name, &Args { k: k.clone(), u, a })
        }
    };
    let every = catch(rsympy_poly::error::ALL, call);
    every.map_err(|e| e.kind.python_name().to_string())
}

#[test]
fn vectors() {
    let path = std::env::var_os("POLYS_VECTORS").map_or_else(
        || PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../oracle/diff/poly_dense.json"),
        PathBuf::from,
    );
    let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let doc: Value = serde_json::from_str(&text).expect("valid JSON");
    let all = std::env::var_os("RSYMPY_DIFF_ALL").is_some();
    let (mut bad, mut unported) = (vec![], 0);
    let rows = doc.as_array().expect("a list");
    assert!(!rows.is_empty());
    for v in rows {
        let start = std::time::Instant::now();
        let got = std::panic::catch_unwind(|| run(v)).unwrap_or_else(|_| Err("PANIC".into()));
        if start.elapsed().as_millis() > 1000 {
            println!("slow: {:?} {v}", start.elapsed());
        }
        let ok = match (&got, v.get("x")) {
            (Ok(r), None) => *r == v["r"],
            (Err(e), Some(x)) => x == e,
            _ => false,
        };
        if got == Err("NotPortedYet".into()) {
            unported += 1;
            if std::env::var_os("RSYMPY_DIFF_UNPORTED").is_some() {
                println!("not ported: {v}");
            }
        } else if !ok {
            bad.push(format!("{v}\n    got {got:?}"));
        }
    }
    if let Some(name) = std::env::var_os("POLYS_LOG") {
        std::fs::write(name, bad.join("\n")).expect("a log file");
    }
    let shown = if all { bad.len() } else { bad.len().min(20) };
    let lines = bad[..shown].join("\n");
    assert!(
        bad.is_empty(),
        "{} of {} wrong:\n{lines}",
        bad.len(),
        rows.len()
    );
    assert_eq!(unported, 0, "vectors that are not ported yet");
}
