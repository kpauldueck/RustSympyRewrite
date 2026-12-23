//! Meijer G-functions as `meijerint` uses them: the constructor and the
//! attributes of `sympy.functions.special.hyper.meijerg`, read off the args
//! `((an, aother), (bm, bother), argument)`.
//!
//! Functions whose class may not be in the class table yet are built by
//! name ([`call_named`]), which raises `NotPortedYet` while the class is
//! missing.

use rsympy_num::Int;

use crate::add::add;
use crate::containers::tuple;
use crate::error::not_ported;
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::testing::class_by_name;

/// `cls(*args)` for the class of this name.
pub(crate) fn call_named(name: &str, args: Vec<Expr>) -> Expr {
    match class_by_name(name) {
        Some(c) => crate::functions::call(c, args),
        None => not_ported(format!("class {name}")),
    }
}

/// `isinstance(e, cls)` for a class without subclasses.
pub(crate) fn is_named(e: &Expr, name: &str) -> bool {
    e.class_name() == name && !e.is_cls(C::AppliedUndef)
}

/// `e.has(cls)` for the classes of these names. (An expression has no
/// object of a class that is not in the class table.)
pub(crate) fn has_named(e: &Expr, names: &[&str]) -> bool {
    let classes: Vec<_> = names
        .iter()
        .filter_map(|n| class_by_name(n))
        .map(crate::basic::Pattern::Class)
        .collect();
    !classes.is_empty() && crate::basic::has(e, &classes)
}

/// The parameters and the argument of a G-function.
#[derive(Clone, Debug)]
pub(crate) struct G {
    pub an: Vec<Expr>,
    pub aother: Vec<Expr>,
    pub bm: Vec<Expr>,
    pub bother: Vec<Expr>,
    pub argument: Expr,
}

impl G {
    /// The attributes of a `meijerg` object.
    pub fn of(e: &Expr) -> G {
        let l = |i: usize, j: usize| e.arg(i).arg(j).args().to_vec();
        G {
            an: l(0, 0),
            aother: l(0, 1),
            bm: l(1, 0),
            bother: l(1, 1),
            argument: e.arg(2).clone(),
        }
    }

    /// `self.ap`.
    pub fn ap(&self) -> Vec<Expr> {
        [self.an.as_slice(), &self.aother].concat()
    }

    /// `self.bq`.
    pub fn bq(&self) -> Vec<Expr> {
        [self.bm.as_slice(), &self.bother].concat()
    }

    /// `(len(bm), len(an), len(ap), len(bq))` as Integers.
    pub fn orders(&self) -> [Expr; 4] {
        [
            self.bm.len(),
            self.an.len(),
            self.an.len() + self.aother.len(),
            self.bm.len() + self.bother.len(),
        ]
        .map(|n| Expr::integer(n as i64))
    }

    /// `self.nu`.
    pub fn nu(&self) -> Expr {
        let sum = |l: &[Expr]| l.iter().fold(s::zero(), |acc, e| acc + e);
        sum(&self.bq()) - sum(&self.ap())
    }

    /// `self.delta`.
    pub fn delta(&self) -> Expr {
        let [m, n, p, q] = self.orders();
        m + n - (p + q) / 2
    }

    /// `self.get_period()`.
    pub fn get_period(&self) -> Expr {
        // This follows from slater's theorem.
        // (None: oo)
        let compute = |l: &[Expr]| -> Option<Int> {
            // (SymPy gives oo as soon as one is not Rational)
            if !l.iter().all(Expr::is_Rational) {
                return None;
            }
            // first check that no two differ by an integer
            for (i, b) in l.iter().enumerate() {
                if l[i + 1..].iter().any(|other| (b - other).is_Integer()) {
                    return None;
                }
            }
            Some(l.iter().fold(Int::ONE, |acc, x| acc.lcm(&x.q())))
        };
        let turns = |n: Option<Int>| match n {
            Some(n) => Expr::integer(2) * s::pi() * Expr::integer(n),
            None => s::infinity(), // (2*pi*oo)
        };
        let beta = compute(&self.bm);
        let alpha = compute(&self.an);
        let [_, _, p, q] = self.orders();
        match p.p().cmp(&q.p()) {
            std::cmp::Ordering::Equal => turns(match (alpha, beta) {
                (Some(a), Some(b)) => Some(a.lcm(&b)),
                _ => None,
            }),
            std::cmp::Ordering::Less => turns(beta),
            std::cmp::Ordering::Greater => turns(alpha),
        }
    }

    /// `meijerg(an, aother, bm, bother, argument)`.
    pub fn build(&self) -> Expr {
        meijerg(
            self.an.clone(),
            self.aother.clone(),
            self.bm.clone(),
            self.bother.clone(),
            self.argument.clone(),
        )
    }

    /// The G-function with other parameters, each `f(a)`, and another
    /// argument.
    pub fn map(&self, f: impl Fn(&Expr) -> Expr, argument: Expr) -> Expr {
        let l = |l: &[Expr]| l.iter().map(&f).collect();
        meijerg(
            l(&self.an),
            l(&self.aother),
            l(&self.bm),
            l(&self.bother),
            argument,
        )
    }
}

/// `meijerg(an, ap, bm, bq, z)`.
pub(crate) fn meijerg(
    an: Vec<Expr>,
    ap: Vec<Expr>,
    bm: Vec<Expr>,
    bq: Vec<Expr>,
    z: Expr,
) -> Expr {
    let pair = |a, b| tuple(vec![tuple(a), tuple(b)]);
    call_named("meijerg", vec![pair(an, ap), pair(bm, bq), z])
}

/// `Add(*l)`.
pub(crate) fn sum(l: &[Expr]) -> Expr {
    add(l.to_vec())
}
