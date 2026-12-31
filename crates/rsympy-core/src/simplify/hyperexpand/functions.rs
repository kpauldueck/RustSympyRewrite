//! `Hyper_Function` and `G_Function`: the parameters of a hypergeometric
//! function and of a Meijer G-function, without the argument.

use crate::compare::{default_sort_key, key_lt, py_sort_by, py_sort_by_reverse};
use crate::containers::tuple;
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::functions::{Hints, mod_};
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::py::PyDict;

use super::deps;

/// `sift(params, _mod1)`: the parameters by their class modulo 1.
pub type Buckets = PyDict<Expr, Vec<Expr>>;

/// `_mod1(x)`: `x` modulo 1, leaving a symbolic part alone.
///
/// A zero is always `Integer(0)` here: in SymPy `Float(0)` and `0` are equal
/// and have the same hash, so as dict keys they are one.
pub fn mod1(x: &Expr) -> Expr {
    if x.is_Number() {
        let m = mod_(x, &s::one());
        return if m.is_Number() && !m.truthy() {
            s::zero()
        } else {
            m
        };
    }
    let (c, x) = x.as_coeff_Add(false);
    ops::add(&mod_(&c, &s::one()), &x)
}

/// `sift(params, _mod1)`.
pub fn sift_mod1(params: &[Expr]) -> Buckets {
    sift(params, mod1)
}

/// `sift(params, key)`.
pub(super) fn sift(params: &[Expr], key: impl Fn(&Expr) -> Expr) -> Buckets {
    let mut m = Buckets::new();
    for i in params {
        m.setdefault_with(key(i), Vec::new).push(i.clone());
    }
    m
}

/// `d[key]` of a `defaultdict(list)`, which does not add the key here.
pub(super) fn bucket<'a>(d: &'a Buckets, key: &Expr) -> &'a [Expr] {
    d.get(key).map_or(&[], Vec::as_slice)
}

/// `bool(a < b)`: a `TypeError` when that cannot be decided.
pub(super) fn is_lt(a: &Expr, b: &Expr) -> bool {
    ops::lt(a, b).truthy()
}

/// `bool(a > 0)`.
pub(super) fn is_positive_number(a: &Expr) -> bool {
    ops::gt(a, &s::zero()).truthy()
}

/// `bool(a <= 0)`.
pub(super) fn is_at_most_zero(a: &Expr) -> bool {
    ops::le(a, &s::zero()).truthy()
}

/// `l.in_order()`.
pub(super) fn sort_by_value(l: &mut [Expr]) {
    py_sort_by(l, is_lt);
}

/// `l.in_order(key=lambda x: default_sort_key(key(x)))`.
pub(super) fn sort_by_default_key(l: &mut Vec<Expr>, key: impl Fn(&Expr) -> Expr) {
    let mut keyed: Vec<_> = l
        .drain(..)
        .map(|x| (default_sort_key(&key(&x), None), x))
        .collect();
    py_sort_by(&mut keyed, |a, b| key_lt(&a.0, &b.0));
    l.extend(keyed.into_iter().map(|(_, x)| x));
}

/// `list(map(expand, params))`.
fn expanded(params: &[Expr]) -> Vec<Expr> {
    params
        .iter()
        .map(|a| a.expand(true, &Hints::default()))
        .collect()
}

/// `(residue class, number of parameters)` for each bucket.
pub type Counts = Vec<(Expr, usize)>;

/// `Hyper_Function`: a generalized hypergeometric function.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HyperFunction {
    pub ap: Vec<Expr>,
    pub bq: Vec<Expr>,
}

impl HyperFunction {
    /// `Hyper_Function(ap, bq)`.
    pub fn new(ap: &[Expr], bq: &[Expr]) -> HyperFunction {
        HyperFunction {
            ap: expanded(ap),
            bq: expanded(bq),
        }
    }

    /// The expression.
    pub fn to_expr(&self) -> Expr {
        crate::construct::raw(
            C::HyperFunction,
            vec![tuple(self.ap.clone()), tuple(self.bq.clone())],
        )
    }

    /// The function an expression of this class stands for.
    pub fn from_expr(e: &Expr) -> Option<HyperFunction> {
        e.is_cls(C::HyperFunction).then(|| HyperFunction {
            ap: e.arg(0).args().to_vec(),
            bq: e.arg(1).args().to_vec(),
        })
    }

    /// `self.sizes`.
    pub fn sizes(&self) -> (usize, usize) {
        (self.ap.len(), self.bq.len())
    }

    /// `self.gamma`: the number of upper parameters that are negative
    /// integers.
    pub fn gamma(&self) -> usize {
        self.ap
            .iter()
            .filter(|x| x.is_integer() == Some(true) && x.is_negative() == Some(true))
            .count()
    }

    /// `self(arg)`.
    pub fn call(&self, arg: &Expr) -> Expr {
        deps::hyper(&self.ap, &self.bq, arg)
    }

    /// `self.build_invariants()`.
    pub fn build_invariants(&self) -> (usize, Counts, Counts) {
        let tr = |b: Buckets| {
            let mut keys: Vec<Expr> = b.keys().cloned().collect();
            if !keys.iter().any(|k| k.is_cls(C::Mod)) {
                sort_by_default_key(&mut keys, Expr::clone);
            }
            keys.into_iter()
                .map(|k| {
                    let n = bucket(&b, &k).len();
                    (k, n)
                })
                .collect()
        };
        (
            self.gamma(),
            tr(sift_mod1(&self.ap)),
            tr(sift_mod1(&self.bq)),
        )
    }

    /// `self.difficulty(func)`: an estimate of how many steps it takes to
    /// reach `func` from `self`; `None` (SymPy's -1) if impossible.
    pub fn difficulty(&self, func: &HyperFunction) -> Option<Expr> {
        if self.gamma() != func.gamma() {
            return None;
        }
        let mut diff = s::zero();
        for (new, old) in [(&func.ap, &self.ap), (&func.bq, &self.bq)] {
            let (new, old) = (sift_mod1(new), sift_mod1(old));
            for m in new
                .keys()
                .chain(old.keys().filter(|k| !new.contains_key(*k)))
            {
                let (mut l1, mut l2) = (bucket(&new, m).to_vec(), bucket(&old, m).to_vec());
                if l1.len() != l2.len() {
                    return None;
                }
                sort_by_value(&mut l1);
                sort_by_value(&mut l2);
                for (i, j) in l1.iter().zip(&l2) {
                    diff = diff + ops::abs(&(i - j));
                }
            }
        }
        Some(diff)
    }

    /// `self._is_suitable_origin()`.
    pub fn is_suitable_origin(&self) -> bool {
        for a in &self.ap {
            for b in &self.bq {
                let d = a - b;
                if d.is_integer() == Some(true) && d.is_negative() == Some(false) {
                    return false;
                }
            }
        }
        if self.ap.iter().any(is_zero) {
            return false;
        }
        !self
            .bq
            .iter()
            .any(|b| b.is_integer() == Some(true) && b.is_nonpositive() == Some(true))
    }

    /// `self.has(x)`.
    pub(super) fn has(&self, x: &Expr) -> bool {
        self.ap.iter().chain(&self.bq).any(|e| e.has(x))
    }

    /// `self.xreplace(repl)`.
    pub(super) fn xreplace(&self, repl: &PyDict<Expr, Expr>) -> HyperFunction {
        let map = |l: &[Expr]| l.iter().map(|x| x.xreplace(repl)).collect::<Vec<_>>();
        HyperFunction::new(&map(&self.ap), &map(&self.bq))
    }
}

/// `x == 0`.
pub(super) fn is_zero(x: &Expr) -> bool {
    x.is_Number() && !x.truthy()
}

/// `G_Function`: a Meijer G-function.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GFunction {
    pub an: Vec<Expr>,
    pub ap: Vec<Expr>,
    pub bm: Vec<Expr>,
    pub bq: Vec<Expr>,
}

impl GFunction {
    /// `G_Function(an, ap, bm, bq)`.
    pub fn new(an: &[Expr], ap: &[Expr], bm: &[Expr], bq: &[Expr]) -> GFunction {
        GFunction {
            an: expanded(an),
            ap: expanded(ap),
            bm: expanded(bm),
            bq: expanded(bq),
        }
    }

    /// The expression.
    pub fn to_expr(&self) -> Expr {
        let parts = [&self.an, &self.ap, &self.bm, &self.bq];
        crate::construct::raw(
            C::GFunction,
            parts.into_iter().map(|p| tuple(p.clone())).collect(),
        )
    }

    /// The function an expression of this class stands for.
    pub fn from_expr(e: &Expr) -> Option<GFunction> {
        let part = |i: usize| e.arg(i).args().to_vec();
        e.is_cls(C::GFunction).then(|| GFunction {
            an: part(0),
            ap: part(1),
            bm: part(2),
            bq: part(3),
        })
    }

    /// `self(z)`.
    pub fn call(&self, z: &Expr) -> Expr {
        deps::meijerg(self, z)
    }

    /// `self.compute_buckets()`: the parameters of `an`, `ap`, `bm` and `bq`
    /// by residue class; `an` and `bq` are sorted downwards, the others
    /// upwards.
    pub fn compute_buckets(&self) -> [Buckets; 4] {
        let sorted = |params: &[Expr], flip: bool| {
            let mut dic = sift_mod1(params);
            for (_, items) in dic.iter_mut() {
                let x0 = items[0].clone();
                let mut keyed: Vec<(Expr, Expr)> = items.drain(..).map(|x| (&x - &x0, x)).collect();
                let lt = |a: &(Expr, Expr), b: &(Expr, Expr)| is_lt(&a.0, &b.0);
                if flip {
                    py_sort_by_reverse(&mut keyed, lt);
                } else {
                    py_sort_by(&mut keyed, lt);
                }
                items.extend(keyed.into_iter().map(|(_, x)| x));
            }
            dic
        };
        [
            sorted(&self.an, true),
            sorted(&self.ap, false),
            sorted(&self.bm, false),
            sorted(&self.bq, true),
        ]
    }

    /// `self.signature`.
    pub fn signature(&self) -> (usize, usize, usize, usize) {
        (self.an.len(), self.ap.len(), self.bm.len(), self.bq.len())
    }

    /// `meijerg(...).delta` of `self(z)`.
    pub(super) fn delta(&self) -> Expr {
        let (n, p, m, q) = self.signature();
        Expr::integer((m + n) as i64) - Expr::rational((n + p + m + q) as i64, 2)
    }
}

/// `int(n)` for `range(n)`: the `TypeError` Python raises for anything but
/// an integer.
pub(super) fn range_len(n: &Expr) -> i64 {
    match n.as_int() {
        Some(i) => match i.as_i64() {
            Some(i) if i < 1 << 24 => i.max(0),
            Some(i) if i <= 0 => 0,
            _ => crate::error::not_ported("a range of this length in hyperexpand"),
        },
        None => raise(
            ErrorKind::TypeError,
            format!(
                "'{}' object cannot be interpreted as an integer",
                n.class_name()
            ),
        ),
    }
}
