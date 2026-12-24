//! `sympy.polys.domains.old_polynomialring.GlobalPolynomialRing`, its field
//! of fractions with the elements `DMF`, and the linear systems over that
//! field, as far as the holonomic functions use them.

use std::rc::Rc;

use rsympy_poly::densebasic::*;
use rsympy_poly::{Dmp, Dom, El, Order};

use crate::error::{ErrorKind, catch_any, not_ported, raise};
use crate::expr::Expr;
use crate::parsing::Obj;
use crate::parsing::instance::Instance;
use crate::polys::DMP;
use crate::polys::dmf::Dmf;
use crate::polys::domains;
use crate::polys::options::Options;
use crate::polys::polyutils::{dict_from_expr, expr_from_dict};

pub(crate) const RING: &str = "sympy.polys.domains.old_polynomialring.GlobalPolynomialRing";

/// `dom.old_poly_ring(*gens)`: the object and what it holds.
#[derive(Clone)]
pub(crate) struct Ring {
    pub inst: Rc<Instance>,
    pub dom: Dom,
    pub gens: Vec<Expr>,
}

fn dmp(p: DMP) -> Obj {
    Obj::Dmp(Rc::new(p))
}

impl Ring {
    pub fn new(dom: &Dom, gens: &[Expr]) -> Ring {
        if gens.is_empty() {
            raise(ErrorKind::GeneratorsNeeded, "generators not specified");
        }
        let lev = gens.len() - 1;
        let k = Obj::Domain(dom.clone());
        let g = Obj::tuple(gens.iter().cloned().map(Obj::Expr).collect());
        let inst = Instance::new(
            RING,
            Obj::None,
            vec![
                ("ngens", Obj::Int((gens.len() as i64).into())),
                ("zero", dmp(DMP::zero(lev, dom))),
                ("one", dmp(DMP::one(lev, dom))),
                ("domain", k.clone()),
                ("dom", k),
                ("symbols", g.clone()),
                ("gens", g),
                ("order", Obj::Order(Order::from_name("grevlex"))),
            ],
        );
        Ring {
            inst,
            dom: dom.clone(),
            gens: gens.to_vec(),
        }
    }

    pub fn of(o: &Obj) -> Option<Ring> {
        let Obj::Inst(inst) = o else { return None };
        if !inst.is(RING) {
            return None;
        }
        let Obj::Domain(dom) = inst.get("dom") else {
            not_ported("an old polynomial ring over this domain");
        };
        let gens = crate::parsing::dispatch::iterate(&inst.get("gens"))
            .into_iter()
            .map(|g| match g {
                Obj::Expr(e) => e,
                g => not_ported(format!("the generator {g:?}")),
            })
            .collect();
        Some(Ring {
            inst: inst.clone(),
            dom,
            gens,
        })
    }

    pub fn obj(&self) -> Obj {
        Obj::Inst(self.inst.clone())
    }

    pub fn zero(&self) -> Obj {
        self.inst.get("zero")
    }

    pub fn one(&self) -> Obj {
        self.inst.get("one")
    }

    fn lev(&self) -> usize {
        self.gens.len() - 1
    }

    /// `self == other`.
    pub fn same(&self, other: &Ring) -> bool {
        self.dom == other.dom
            && self.gens == other.gens
            && match (self.inst.get("order"), other.inst.get("order")) {
                (Obj::Order(a), Obj::Order(b)) => a == b,
                _ => not_ported("comparing monomial orders"),
            }
    }

    /// `self(rep)`.
    #[allow(clippy::wrong_self_convention)] // SymPy's name
    pub fn from_list(&self, rep: Dmp) -> DMP {
        DMP::new(rep, &self.dom, self.lev())
    }

    /// `self.to_sympy(a)`.
    pub fn to_sympy(&self, a: &DMP) -> Expr {
        let d = a.to_sympy_dict(false);
        expr_from_dict(d.iter().map(|(m, c)| (m.clone(), c.clone())), &self.gens)
    }

    fn dict(&self, e: &Expr) -> Terms {
        let opt = Options {
            gens: self.gens.clone(),
            ..Options::default()
        };
        let (rep, _) = dict_from_expr(e, &opt);
        rep.iter()
            .map(|(m, c)| (m.clone(), domains::from_sympy(&self.dom, c)))
            .collect()
    }

    /// `self.from_sympy(e)`.
    #[allow(clippy::wrong_self_convention)] // SymPy's name
    pub fn from_sympy(&self, e: &Expr) -> DMP {
        let opt = Options {
            gens: self.gens.clone(),
            ..Options::default()
        };
        // (only `dict_from_basic` is inside the `try`)
        if catch_any(&[ErrorKind::PolynomialError], || dict_from_expr(e, &opt)).is_err() {
            raise(
                ErrorKind::CoercionFailed,
                format!("Cannot convert {e} to type {}", self.str()),
            );
        }
        DMP::from_dict(&self.dict(e), self.lev(), &self.dom)
    }

    pub fn str(&self) -> String {
        let gens: Vec<String> = self.gens.iter().map(Expr::to_string).collect();
        format!("{}[{}]", domains::name(&self.dom), gens.join(","))
    }

    // the field of fractions, `self.get_field()`

    pub fn frac_zero(&self) -> Dmf {
        Dmf::zero(self.lev(), &self.dom)
    }

    pub fn frac_one(&self) -> Dmf {
        Dmf::one(self.lev(), &self.dom)
    }

    /// `K.new(rep)`.
    pub fn frac(&self, num: Dmp) -> Dmf {
        Dmf::make(num, None, self.lev(), &self.dom)
    }

    /// `K((num, den))`.
    pub fn frac_of(&self, num: Dmp, den: Dmp) -> Dmf {
        Dmf::make(num, Some(den), self.lev(), &self.dom)
    }

    /// `K.from_sympy(e)`.
    pub fn frac_from_sympy(&self, e: &Expr) -> Dmf {
        let (p, q) = e.as_numer_denom();
        let part = |e: &Expr| dmp_from_dict(&self.dict(e), self.lev(), &self.dom);
        self.frac_of(part(&p), part(&q)).cancel()
    }
}

/// What the holonomic functions do with fractions.
pub(crate) trait Fraction {
    /// `DMFdiff(self, K)`.
    fn diff(&self) -> Dmf;
    /// The coefficients of numerator and denominator from the constant
    /// ones up.
    fn coefficients(&self) -> (Vec<El>, Vec<El>);
}

impl Fraction for Dmf {
    fn diff(&self) -> Dmf {
        let (p, q) = (self.numer(), self.denom());
        let num = p.neg().mul(&q.diff(1, 0)).add(&q.mul(&p.diff(1, 0)));
        Dmf::make(num.rep, Some(q.pow(2).rep), self.lev, &self.dom)
    }

    fn coefficients(&self) -> (Vec<El>, Vec<El>) {
        if self.lev != 0 {
            not_ported("DMFsubs of a fraction in more than one variable");
        }
        let up = |p: &Dmp| p.iter().rev().cloned().collect();
        (up(&self.num), up(&self.den))
    }
}

// ---------------------------------------------------------------------------
// linear systems

type Row = std::collections::BTreeMap<usize, Dmf>;

/// `sdm_irref(A)`: the rows of the reduced form.
/// (SymPy goes through sets of column indices, which are small ints: a
/// `BTreeMap` has their order.)
fn sdm_irref(rows: Vec<Row>) -> Vec<Row> {
    let mut rows: Vec<Row> = rows.into_iter().filter(|r| !r.is_empty()).collect();
    let first = |r: &Row| *r.keys().next().expect("a nonzero row");
    rows.sort_by_key(first);
    // the rows seen, by the column of their pivot
    let mut seen: std::collections::BTreeMap<usize, Row> = Default::default();
    /// `a - f*b` but for the column `skip`, which leaves `a`.
    fn cancel(a: &mut Row, f: &Dmf, b: &Row, skip: usize) {
        a.remove(&skip);
        for (k, bk) in b.iter().filter(|(k, _)| **k != skip) {
            let v = match a.get(k) {
                None => f.neg().mul(bk),
                Some(ak) => ak.sub(&f.mul(bk)),
            };
            if v.is_zero() {
                a.remove(k);
            } else {
                a.insert(*k, v);
            }
        }
    }
    while let Some(mut ai) = rows.pop() {
        ai.retain(|j, _| seen.get(j).is_none_or(|r| r.len() != 1));
        let met: Vec<usize> = ai
            .keys()
            .copied()
            .filter(|j| seen.contains_key(j))
            .collect();
        for j in met {
            let f = ai[&j].clone();
            cancel(&mut ai, &f, &seen[&j], j);
        }
        let Some((&j, p)) = ai.iter().next() else {
            continue;
        };
        let inv = p.inv();
        for v in ai.values_mut() {
            *v = v.mul(&inv);
        }
        for ak in seen.values_mut() {
            if let Some(f) = ak.get(&j).cloned() {
                cancel(ak, &f, &ai, j);
            }
        }
        seen.insert(j, ai);
    }
    seen.into_values().collect()
}

/// `ddm_irref(a)`: the pivots; `a` becomes its reduced form.
fn ddm_irref(a: &mut [Vec<Dmf>]) -> Vec<usize> {
    let (m, n) = (a.len(), a.first().map_or(0, Vec::len));
    let mut pivots = Vec::new();
    let mut i = 0;
    for j in 0..n {
        if i >= m {
            break;
        }
        let Some(ip) = (i..m).find(|&ip| !a[ip][j].is_zero()) else {
            continue;
        };
        a.swap(i, ip);
        let inv = a[i][j].inv();
        for x in &mut a[i][j..] {
            *x = x.mul(&inv);
        }
        let ai = a[i].clone();
        for (k, ak) in a.iter_mut().enumerate() {
            if k == i || ak[j].is_zero() {
                continue;
            }
            let akj = ak[j].clone();
            ak[j] = ak[j].sub(&akj);
            for l in j + 1..n {
                ak[l] = ak[l].sub(&akj.mul(&ai[l]));
            }
        }
        pivots.push(j);
        i += 1;
    }
    pivots
}

/// `_find_nonzero_solution(r, homosys)` for a zero right hand side, where
/// `columns` are the columns of `r`: the sum of the vectors that span its
/// null space; `None` for the zero vector.
pub(crate) fn find_nonzero_solution(ring: &Ring, columns: &[Vec<Dmf>]) -> Option<Vec<Dmf>> {
    let n = columns.len();
    let m = columns.first().map_or(0, Vec::len);
    let zero = ring.frac_zero();
    let one = ring.frac_one();
    let rows: Vec<Row> = (0..m)
        .map(|i| {
            (0..n)
                .filter(|&j| !columns[j][i].is_zero())
                .map(|j| (j, columns[j][i].clone()))
                .collect()
        })
        .collect();
    // (the column of zeros for the right hand side never has a pivot)
    let mut a: Vec<Vec<Dmf>> = sdm_irref(rows)
        .into_iter()
        .map(|r| {
            (0..n)
                .map(|j| r.get(&j).cloned().unwrap_or_else(|| zero.clone()))
                .collect()
        })
        .collect();
    let pivots = ddm_irref(&mut a);
    let mut sol = vec![zero.clone(); n];
    for i in (0..n).filter(|i| !pivots.contains(i)) {
        let mut v = vec![zero.clone(); n];
        v[i] = match pivots.first() {
            Some(&p) => a[0][p].clone(),
            None => one.clone(),
        };
        for (row, &p) in a.iter().zip(&pivots) {
            v[p] = v[p].sub(&row[i]);
        }
        for (s, x) in sol.iter_mut().zip(&v) {
            *s = s.add(&one.mul(x));
        }
    }
    let sol: Vec<Dmf> = sol.iter().map(|x| zero.add(x)).collect();
    sol.iter().any(|x| !x.is_zero()).then_some(sol)
}
