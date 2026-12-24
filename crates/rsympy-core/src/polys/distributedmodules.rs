//! `sympy.polys.distributedmodules`: elements of free modules over
//! (localizations of) polynomial rings, and their standard bases.
//!
//! An [`Sdm`] is a list of terms, the largest first. The first exponent of
//! a monomial is the index of the module's generator, the others belong to
//! the variables. The order may be any [`Order`], a local one too; a module
//! order that compares the generators by one order and the variables by
//! another is `Order::Product` of both (`ModuleOrder` in
//! `sympy.polys.agca.modules`).

use rsympy_num::Int;
use rsympy_poly::monomials::{monomial_deg, monomial_div, monomial_lcm, monomial_mul};
use rsympy_poly::{Dom, El, Monom, Order};

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::numbers::s;
use crate::py::{PyDict, PyIntSet, py_int_hash, py_tuple_hash};

use super::domains::convert_expr;
use super::options::Options;
use super::poly::Poly;
use super::polyutils::parallel_dict_from_expr;

/// A term: the monomial and its coefficient.
pub type Term = (Monom, El);

/// An element of a free module.
pub type Sdm = Vec<Term>;

/// `sdm_monomial_mul(M, X)`.
pub fn sdm_monomial_mul(m: &[i64], x: &[i64]) -> Monom {
    let mut out = vec![index(m)];
    out.extend(monomial_mul(x, &m[1..]));
    out
}

/// `sdm_monomial_deg(M)`.
pub fn sdm_monomial_deg(m: &[i64]) -> i64 {
    monomial_deg(m.get(1..).unwrap_or(&[]))
}

/// `sdm_monomial_lcm(A, B)`.
pub fn sdm_monomial_lcm(a: &[i64], b: &[i64]) -> Monom {
    let mut out = vec![index(a)];
    out.extend(monomial_lcm(&a[1..], b.get(1..).unwrap_or(&[])));
    out
}

/// `sdm_monomial_divides(A, B)`.
pub fn sdm_monomial_divides(a: &[i64], b: &[i64]) -> bool {
    index(a) == index(b) && a[1..].iter().zip(&b[1..]).all(|(a, b)| a <= b)
}

/// `M[0]`, the index of the module's generator.
fn index(m: &[i64]) -> i64 {
    *m.first().unwrap_or_else(|| out_of_range("tuple"))
}

fn out_of_range(what: &str) -> ! {
    raise(
        ErrorKind::IndexError,
        format!("{what} index out of range"),
    )
}

/// `sdm_LC(f, K)`.
pub fn sdm_lc(f: &[Term], k: &Dom) -> El {
    f.first().map_or_else(|| k.zero(), |t| t.1.clone())
}

/// `sdm_LM(f)`.
pub fn sdm_lm(f: &[Term]) -> &Monom {
    &sdm_lt(f).0
}

/// `sdm_LT(f)`.
pub fn sdm_lt(f: &[Term]) -> &Term {
    f.first().unwrap_or_else(|| out_of_range("list"))
}

/// `sdm_from_dict(d, O)`, for terms with different monomials.
pub fn sdm_from_dict(d: Vec<Term>, o: &Order) -> Sdm {
    let mut f = d;
    sdm_sort(&mut f, o);
    f.retain(|t| t.1.truthy());
    f
}

/// `sdm_sort(f, O)`.
pub fn sdm_sort<C>(f: &mut [(Monom, C)], o: &Order) {
    f.sort_by(|a, b| o.cmp(&b.0, &a.0));
}

/// `sdm_add(f, g, O, K)`.
pub fn sdm_add(f: &[Term], g: &[Term], o: &Order, k: &Dom) -> Sdm {
    let mut h: PyDict<Monom, El> = PyDict::new();
    for (m, c) in f {
        h.insert(m.clone(), c.clone());
    }
    for (m, c) in g {
        let coeff = match h.get(m) {
            Some(d) => k.add(d, c),
            None => {
                h.insert(m.clone(), c.clone());
                continue;
            }
        };
        if coeff.truthy() {
            h.insert(m.clone(), coeff);
        } else {
            h.remove(m);
        }
    }
    sdm_from_dict(h.iter().map(|(m, c)| (m.clone(), c.clone())).collect(), o)
}

/// `sdm_mul_term(f, (X, c), O, K)`.
pub fn sdm_mul_term(f: &[Term], x: &[i64], c: &El, k: &Dom) -> Sdm {
    if f.is_empty() || !c.truthy() {
        return vec![];
    }
    let one = k.is_one(c);
    f.iter()
        .map(|(m, d)| {
            let d = if one { d.clone() } else { k.mul(d, c) };
            (sdm_monomial_mul(m, x), d)
        })
        .collect()
}

/// `sdm_deg(f)`.
pub fn sdm_deg<C>(f: &[(Monom, C)]) -> i64 {
    f.iter()
        .map(|t| sdm_monomial_deg(&t.0))
        .max()
        .unwrap_or_else(|| {
            raise(
                ErrorKind::ValueError,
                "max() iterable argument is empty",
            )
        })
}

/// `sdm_ecart(f)`.
pub fn sdm_ecart<C>(f: &[(Monom, C)]) -> i64 {
    let deg = sdm_deg(f);
    deg - sdm_monomial_deg(&f[0].0)
}

/// `sdm_from_vector(vec, O, K, **opts)`.
pub fn sdm_from_vector(vec: &[Expr], o: &Order, k: &Dom, opt: &Options) -> Sdm {
    let (dics, _) = parallel_dict_from_expr(vec, opt);
    let mut out = vec![];
    for (i, d) in dics.iter().enumerate() {
        for (m, c) in d.iter() {
            let mut monom = vec![i as i64];
            monom.extend(m);
            out.push((monom, convert_expr(k, c)));
        }
    }
    sdm_from_dict(out, o)
}

/// `sdm_to_vector(f, gens, K, n)`.
pub fn sdm_to_vector(f: &[Term], gens: &[Expr], k: &Dom, n: Option<usize>) -> Vec<Expr> {
    // (dict(f): the last coefficient of a monomial counts)
    let mut dic: PyDict<&Monom, &El> = PyDict::new();
    for (m, c) in f {
        dic.insert(m, c);
    }
    let mut dics: PyDict<i64, Vec<Term>> = PyDict::new();
    for (m, c) in dic.iter() {
        if m.len() != gens.len() + 1 || gens.is_empty() {
            not_ported("sdm_to_vector: monomials that do not fit the generators");
        }
        dics.setdefault_with(m[0], Vec::new)
            .push((m[1..].to_vec(), (*c).clone()));
    }
    let n = n.filter(|n| *n != 0).unwrap_or(dics.len());
    (0..n as i64)
        .map(|i| match dics.get(&i) {
            Some(terms) => Poly::from_terms(terms.iter().cloned().collect(), k, gens).as_expr(),
            None => s::zero(),
        })
        .collect()
}

/// The two multiples whose sum is the s-polynomial: `(m1, m2, c)`, for
/// `m1*f + c*m2*g`; `None` where it is zero by definition.
fn cancelling(f: &[Term], g: &[Term], k: &Dom) -> Option<(Monom, Monom, El)> {
    if f.is_empty() || g.is_empty() {
        return None;
    }
    let (lm1, lm2) = (sdm_lm(f), sdm_lm(g));
    if index(lm1) != index(lm2) {
        return None;
    }
    let (lm1, lm2) = (&lm1[1..], &lm2[1..]);
    let lcm = monomial_lcm(lm1, lm2);
    let c = k.quo(&k.neg(&sdm_lc(f, k)), &sdm_lc(g, k));
    let part = |m: &[i64]| monomial_div(&lcm, m).expect("the lcm is a multiple");
    Some((part(lm1), part(lm2), c))
}

/// `sdm_spoly(f, g, O, K)`.
pub fn sdm_spoly(f: &[Term], g: &[Term], o: &Order, k: &Dom) -> Sdm {
    match cancelling(f, g, k) {
        Some(by) => combine(f, g, &by, o, k),
        None => vec![],
    }
}

fn combine(f: &[Term], g: &[Term], by: &(Monom, Monom, El), o: &Order, k: &Dom) -> Sdm {
    let (m1, m2, c) = by;
    sdm_add(
        &sdm_mul_term(f, m1, &k.one(), k),
        &sdm_mul_term(g, m2, c, k),
        o,
        k,
    )
}

/// `sdm_spoly(f, g, O, K, phantom)`: the same operations on a second pair.
/// `None` where SymPy gives a single zero element for both results.
pub fn sdm_spoly_phantom(
    f: &[Term],
    g: &[Term],
    o: &Order,
    k: &Dom,
    phantom: (&[Term], &[Term]),
) -> Option<(Sdm, Sdm)> {
    let by = cancelling(f, g, k)?;
    Some((
        combine(f, g, &by, o, k),
        combine(phantom.0, phantom.1, &by, o, k),
    ))
}

/// The function that `sdm_groebner` is given for the normal form.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NormalForm {
    /// `sdm_nf_mora`.
    Mora,
    /// `sdm_nf_buchberger`.
    Buchberger,
    /// `sdm_nf_buchberger_reduced`, which takes no `phantom`.
    BuchbergerReduced,
}

impl NormalForm {
    /// `NF(f, G, O, K)`.
    pub fn apply(self, f: &[Term], g: &[Sdm], o: &Order, k: &Dom) -> Sdm {
        match self {
            NormalForm::Mora => sdm_nf_mora(f, g, o, k),
            NormalForm::Buchberger => sdm_nf_buchberger(f, g, o, k),
            NormalForm::BuchbergerReduced => sdm_nf_buchberger_reduced(f, g, o, k),
        }
    }

    /// `NF(f, G, O, K, phantom)`.
    pub fn apply_phantom(
        self,
        f: &[Term],
        g: &[Sdm],
        o: &Order,
        k: &Dom,
        phantom: (&[Term], &[Sdm]),
    ) -> (Sdm, Sdm) {
        match self {
            NormalForm::Mora | NormalForm::Buchberger => {
                normal_form(f, g, o, k, Some(phantom), self == NormalForm::Mora)
            }
            NormalForm::BuchbergerReduced => raise(
                ErrorKind::TypeError,
                "sdm_nf_buchberger_reduced() got an unexpected keyword argument 'phantom'",
            ),
        }
    }
}

/// `sdm_nf_mora` and `sdm_nf_buchberger`.
fn normal_form(
    f: &[Term],
    g: &[Sdm],
    o: &Order,
    k: &Dom,
    phantom: Option<(&[Term], &[Sdm])>,
    mora: bool,
) -> (Sdm, Sdm) {
    let mut h = f.to_vec();
    let mut t = g.to_vec();
    let mut hp = phantom.map_or_else(Vec::new, |p| p.0.to_vec());
    let mut tp = phantom.map_or_else(Vec::new, |p| p.1.to_vec());
    while !h.is_empty() {
        // zip(T, Tp), where Tp has no end without a phantom
        let n = if phantom.is_some() {
            t.len().min(tp.len())
        } else {
            t.len()
        };
        let fits = |i: &usize| sdm_monomial_divides(sdm_lm(&t[*i]), sdm_lm(&h));
        let found = if mora {
            (0..n).filter(fits).min_by_key(|i| sdm_ecart(&t[*i]))
        } else {
            (0..n).find(fits)
        };
        let Some(i) = found else { break };
        let by = cancelling(&h, &t[i], k).expect("the leading terms cancel");
        let next = combine(&h, &t[i], &by, o, k);
        let next_hp = phantom.map(|_| combine(&hp, &tp[i], &by, o, k));
        let longer = mora && sdm_ecart(&t[i]) > sdm_ecart(&h);
        let last = std::mem::replace(&mut h, next);
        let last_hp = next_hp.map(|v| std::mem::replace(&mut hp, v));
        if longer {
            t.push(last);
            tp.extend(last_hp);
        }
    }
    (h, hp)
}

/// `sdm_nf_mora(f, G, O, K)`.
pub fn sdm_nf_mora(f: &[Term], g: &[Sdm], o: &Order, k: &Dom) -> Sdm {
    normal_form(f, g, o, k, None, true).0
}

/// `sdm_nf_buchberger(f, G, O, K)`.
pub fn sdm_nf_buchberger(f: &[Term], g: &[Sdm], o: &Order, k: &Dom) -> Sdm {
    normal_form(f, g, o, k, None, false).0
}

/// `sdm_nf_buchberger_reduced(f, G, O, K)`.
pub fn sdm_nf_buchberger_reduced(f: &[Term], g: &[Sdm], o: &Order, k: &Dom) -> Sdm {
    let mut h = vec![];
    let mut rest = f.to_vec();
    while !rest.is_empty() {
        rest = sdm_nf_buchberger(&rest, g, o, k);
        if !rest.is_empty() {
            h = sdm_add(&h, &rest[..1], o, k);
            rest.remove(0);
        }
    }
    h
}

/// A critical pair `(i, j, s, t)`: two elements, the sugar, and the lcm of
/// the leading monomials.
#[derive(Clone)]
struct Pair {
    i: usize,
    j: usize,
    sugar: i64,
    lcm: Monom,
}

/// The basis that `sdm_groebner` builds.
struct Builder<'a> {
    o: &'a Order,
    s: Vec<Sdm>,
    sugars: Vec<i64>,
    pairs: Vec<Pair>,
}

impl Builder<'_> {
    fn lm(&self, i: usize) -> &Monom {
        sdm_lm(&self.s[i])
    }

    /// `Ssugar(i, j)`.
    fn sugar(&self, i: usize, j: usize) -> i64 {
        let (a, b) = (self.lm(i), self.lm(j));
        (self.sugars[i] - sdm_monomial_deg(a)).max(self.sugars[j] - sdm_monomial_deg(b))
            + sdm_monomial_deg(&sdm_monomial_lcm(a, b))
    }

    /// `ourkey`.
    fn cmp(&self, p: &Pair, q: &Pair) -> std::cmp::Ordering {
        (p.sugar.cmp(&q.sugar))
            .then_with(|| self.o.cmp(&p.lcm, &q.lcm))
            .then_with(|| p.j.cmp(&q.j))
    }

    /// `update(f, sugar, P)`.
    fn update(&mut self, f: Sdm, sugar: i64) {
        if f.is_empty() {
            return;
        }
        let k = self.s.len();
        self.s.push(f);
        self.sugars.push(sugar);
        let lmf = self.lm(k).clone();
        // the chain criterion
        let keep = |p: &Pair| {
            if lmf[0] != p.lcm[0] {
                return true;
            }
            let (tik, tjk) = (
                sdm_monomial_lcm(&lmf, self.lm(p.i)),
                sdm_monomial_lcm(&lmf, self.lm(p.j)),
            );
            !(tik != p.lcm
                && tjk != p.lcm
                && sdm_monomial_divides(&tik, &p.lcm)
                && sdm_monomial_divides(&tjk, &p.lcm))
        };
        let mut pairs: Vec<Pair> = self.pairs.iter().filter(|p| keep(p)).cloned().collect();
        // the new pairs
        let mut new: Vec<Pair> = (0..k)
            .filter(|i| lmf[0] == self.lm(*i)[0])
            .map(|i| Pair {
                i,
                j: k,
                sugar: self.sugar(i, k),
                lcm: sdm_monomial_lcm(&lmf, self.lm(i)),
            })
            .collect();
        new.sort_by(|p, q| self.cmp(p, q));
        let kept = |j: &usize| {
            !new[..*j]
                .iter()
                .any(|p| sdm_monomial_divides(&p.lcm, &new[*j].lcm))
        };
        let kept: Vec<Pair> = (0..new.len())
            .rev()
            .filter(kept)
            .map(|j| new[j].clone())
            .collect();
        pairs.extend(kept);
        pairs.sort_by(|p, q| self.cmp(q, p));
        self.pairs = pairs;
    }
}

/// `sdm_groebner(G, NF, O, K)`.
pub fn sdm_groebner(g: &[Sdm], nf: NormalForm, o: &Order, k: &Dom) -> Vec<Sdm> {
    groebner(g, nf, o, k, false).0
}

/// `sdm_groebner(G, NF, O, K, extended=True)`: the basis, and each of its
/// elements by the elements of `G`.
pub fn sdm_groebner_extended(
    g: &[Sdm],
    nf: NormalForm,
    o: &Order,
    k: &Dom,
) -> (Vec<Sdm>, Vec<Sdm>) {
    groebner(g, nf, o, k, true)
}

fn groebner(
    g: &[Sdm],
    nf: NormalForm,
    o: &Order,
    k: &Dom,
    extended: bool,
) -> (Vec<Sdm>, Vec<Sdm>) {
    let Some(first) = g.iter().find(|f| !f.is_empty()) else {
        return (vec![], vec![]);
    };
    let numgens = first[0].0.len() - 1;
    let mut b = Builder {
        o,
        s: vec![],
        sugars: vec![],
        pairs: vec![],
    };
    let mut coefficients: Vec<Sdm> = vec![];
    for (i, f) in g.iter().enumerate() {
        b.update(f.clone(), sdm_deg(f));
        if extended && !f.is_empty() {
            let mut m = vec![0; numgens + 1];
            m[0] = i as i64;
            coefficients.push(sdm_from_dict(vec![(m, k.one())], o));
        }
    }
    while let Some(Pair { i, j, .. }) = b.pairs.pop() {
        let (f, g) = (&b.s[i], &b.s[j]);
        let h = if extended {
            let phantom = (&coefficients[i][..], &coefficients[j][..]);
            let (sp, coeff) =
                sdm_spoly_phantom(f, g, o, k, phantom).expect("a pair with one generator");
            let (h, hcoeff) = nf.apply_phantom(&sp, &b.s, o, k, (&coeff, &coefficients));
            if !h.is_empty() {
                coefficients.push(hcoeff);
            }
            h
        } else {
            nf.apply(&sdm_spoly(f, g, o, k), &b.s, o, k)
        };
        let sugar = b.sugar(i, j);
        b.update(h, sugar);
    }
    let mut left = interreduce(&b.s, k);
    left.sort_by(|i, j| o.cmp(b.lm(*j), b.lm(*i)));
    let coefficients = match extended {
        true => left.iter().map(|i| coefficients[*i].clone()).collect(),
        false => vec![],
    };
    (
        left.iter().map(|i| b.s[*i].clone()).collect(),
        coefficients,
    )
}

/// The elements whose leading monomial no other's divides. SymPy keeps them
/// in a set, and of two with the same leading monomial the one that it finds
/// first there.
fn interreduce(s: &[Sdm], k: &Dom) -> Vec<usize> {
    let divided = |j: &usize| {
        let b = sdm_lm(&s[*j]);
        s.iter()
            .any(|a| sdm_lm(a) != b && sdm_monomial_divides(sdm_lm(a), b))
    };
    let mut left: Vec<usize> = (0..s.len()).filter(|j| !divided(j)).collect();
    let tie = |i: &usize, j: &usize| i != j && sdm_lm(&s[*i]) == sdm_lm(&s[*j]);
    if !left.iter().any(|i| left.iter().any(|j| tie(i, j))) {
        return left;
    }
    let mut set = PyIntSet::new();
    for (i, f) in s.iter().enumerate() {
        let i = Int::from(i as i64);
        let hash = py_tuple_hash(&[hash_sdm(f, k), py_int_hash(&i)]);
        set.add_hashed(i, hash);
    }
    let at = |i: &usize| set.iter().position(|j| j.as_usize() == Some(*i));
    let all = left.clone();
    left.retain(|i| all.iter().all(|j| !tie(i, j) || at(i) < at(j)));
    left
}

/// `hash(tuple(f))`.
fn hash_sdm(f: &[Term], k: &Dom) -> u64 {
    let terms: Vec<u64> = f
        .iter()
        .map(|(m, c)| {
            let m: Vec<u64> = m.iter().map(|e| py_int_hash(&Int::from(*e))).collect();
            py_tuple_hash(&[py_tuple_hash(&m), hash_el(c, k)])
        })
        .collect();
    py_tuple_hash(&terms)
}

/// `hash(c)`, where Python has the same in every run.
fn hash_el(c: &El, k: &Dom) -> u64 {
    let rational = |n: &Int, d: &Int| -> u64 {
        // hash(hash(abs(n))*pow(d, -1, P)), and P = 2**61 - 1 is a prime
        let p = Int::from((1i64 << 61) - 1);
        let d = d.py_mod(&p).expect("not zero");
        if d.is_zero() {
            not_ported("the hash of this fraction");
        }
        let inv = rsympy_poly::domain::zz_invert(&d, &p);
        let h = (n.abs().py_mod(&p).expect("not zero") * inv)
            .py_mod(&p)
            .expect("not zero");
        py_int_hash(&if n.is_negative() { -h } else { h })
    };
    match (c, k) {
        (El::Int(n), _) => py_int_hash(n),
        (El::Rat(q), _) => rational(q.numer(), q.denom()),
        (El::Ff(n), Dom::FF(f)) => py_tuple_hash(&[py_int_hash(n), py_int_hash(&f.modulus)]),
        (El::GaussZ(z), _) => py_tuple_hash(&[py_int_hash(&z.0), py_int_hash(&z.1)]),
        (El::GaussQ(z), _) => py_tuple_hash(&[
            rational(z.0.numer(), z.0.denom()),
            rational(z.1.numer(), z.1.denom()),
        ]),
        _ => not_ported("sdm_groebner: a choice that hangs on the hash of a coefficient"),
    }
}
