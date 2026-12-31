//! `_meijergexpand`: direct formulae and Slater's theorem.

use rsympy_num::Int;

use crate::error::{ErrorKind, raise};
use crate::expand::expand_func;
use crate::expr::Expr;
use crate::functions::complexes::polar_lift;
use crate::functions::factorials::{factorial, rf};
use crate::functions::gamma::gamma;
use crate::functions::piecewise::piecewise;
use crate::functions::{abs, mod_};
use crate::numbers::s;
use crate::relational;
use crate::simptools::count_ops;
use crate::symbol::dummy;

use super::deps::{count_class, has_class, powdenest_polar, residue, simp_rational};
use super::expand::{After, expand_hyper_with};
use super::formula::{MeijerFormulaCollection, has_infinity};
use super::functions::{Buckets, GFunction, HyperFunction, bucket, is_zero};
use super::operators::{Operator, apply_operators, derivative_operator, reduce_order_meijer};
use super::plan::devise_plan_meijer;
use super::recognize::sign_power;
use super::{sign, z_derivative};

/// A condition of `do_slater`: a Python `bool`, or a relation.
#[derive(Clone, Debug, PartialEq)]
enum Cond {
    True,
    False,
    When(Expr),
}

impl Cond {
    fn subs(self, old: &Expr, new: &Expr) -> Cond {
        match self {
            Cond::When(e) => Cond::When(e.subs(old, new)),
            c => c,
        }
    }

    fn to_expr(&self) -> Expr {
        match self {
            Cond::True => s::true_(),
            Cond::False => s::false_(),
            Cond::When(e) => e.clone(),
        }
    }
}

/// `can_do(pbm, pap)`: whether Slater's theorem applies.
fn can_do(pbm: &Buckets, pap: &Buckets) -> bool {
    pbm.iter()
        .all(|(i, b)| b.len() <= 1 || bucket(pap, i).len() + 1 >= b.len())
}

/// `int(round(e))`.
fn rounded(e: &Expr) -> Int {
    let r = if e.is_Integer() {
        e.clone()
    } else {
        crate::rounding::round(e, None)
    };
    match r.as_int() {
        Some(i) => i.clone(),
        None => raise(ErrorKind::TypeError, format!("Cannot convert {e} to int")),
    }
}

fn index(e: &Expr) -> i64 {
    match rounded(e).as_i64() {
        Some(i) if i < 1 << 20 => i,
        _ => crate::error::not_ported("_meijergexpand: this many residues"),
    }
}

/// `l.remove(x)`.
fn remove(l: &mut Vec<Expr>, x: &Expr) {
    match l.iter().position(|y| y == x) {
        Some(i) => {
            l.remove(i);
        }
        None => raise(ErrorKind::ValueError, "list.remove(x): x not in list"),
    }
}

/// The parameters of `do_slater`, in its order (which is not that of
/// `G_Function`).
struct Slater<'a> {
    an: &'a [Expr],
    bm: &'a [Expr],
    ap: &'a [Expr],
    bq: &'a [Expr],
    /// The operators to apply, in terms of `z`.
    ops: &'a [Operator],
    /// `Dummy('t')` of `_meijergexpand`.
    t: &'a Expr,
    z: &'a Expr,
    /// The value that is eventually put in for `z`.
    zfinal: &'a Expr,
}

impl Slater<'_> {
    /// `do_slater(an, bm, ap, bq, z, zfinal)`.
    fn run(&self) -> (Expr, Cond) {
        let (an, bm, ap, bq) = (self.an, self.bm, self.ap, self.bq);
        let [_, pbm, pap, _] = GFunction::new(an, bm, ap, bq).compute_buckets();
        if !can_do(&pbm, &pap) {
            return (s::zero(), Cond::False);
        }

        let (p, q) = (an.len() + ap.len(), bm.len() + bq.len());
        let cond = if p == q {
            Cond::When(relational::lt(&abs(self.z), &s::one()))
        } else if p < q {
            Cond::True
        } else {
            return (s::zero(), Cond::False);
        };

        let mut res = s::zero();
        for (m, b) in pbm.iter() {
            res = match b.as_slice() {
                [bh] => res + self.single(bh),
                _ => self.multiple(res, b, bucket(&pap, m)),
            };
        }
        (res, cond)
    }

    /// `_hyperexpand` for `Hyper_Function(nap, nbq)` at `k*zfinal`, times
    /// `(t/k)**e`.
    fn hyper(&self, nap: &[Expr], nbq: &[Expr], k: &Expr, e: &Expr) -> Expr {
        // NOTE even though k "is" +-1, this has to be t/k instead of
        //      t*k ... we are using polar numbers for consistency!
        let after = After {
            ops0: self.ops,
            z0: self.t.clone(),
            premult: (self.t / k).pow(e),
            prem: e.clone(),
        };
        let func = HyperFunction::new(nap, nbq);
        expand_hyper_with(&func, &(k * self.zfinal), &after, None)
    }

    /// The term of a `bh` that is alone in its residue class.
    fn single(&self, bh: &Expr) -> Expr {
        let (an, bm, ap, bq) = (self.an, self.bm, self.ap, self.bq);
        let one = &s::one();
        let mut fac = s::one();
        let mut bo = bm.to_vec();
        remove(&mut bo, bh);
        for bj in &bo {
            fac = fac * gamma(&(bj - bh));
        }
        for aj in an {
            fac = fac * gamma(&(one + bh - aj));
        }
        for bj in bq {
            fac = fac / gamma(&(one + bh - bj));
        }
        for aj in ap {
            fac = fac / gamma(&(aj - bh));
        }
        let from_bh = |a: &Expr| one + bh - a;
        let nap: Vec<Expr> = an.iter().chain(ap).map(from_bh).collect();
        let nbq: Vec<Expr> = bo.iter().chain(bq).map(from_bh).collect();

        let k = polar_lift(&sign(ap.len().abs_diff(bm.len())));
        fac * self.hyper(&nap, &nbq, &k, bh)
    }

    /// Adds the terms of a residue class `pbm_m` with several parameters.
    fn multiple(&self, mut res: Expr, pbm_m: &[Expr], pap_m: &[Expr]) -> Expr {
        let (an, bm, ap, bq, z) = (self.an, self.bm, self.ap, self.bq, self.z);
        let one = &s::one();
        let b_ = &pbm_m[0];
        let ki: Vec<Expr> = pbm_m[1..].iter().map(|bi| bi - b_).collect();
        let u = ki.len();
        let li: Vec<Expr> = pap_m.iter().take(u + 1).map(|ai| ai - b_).collect();
        let mut bo = bm.to_vec();
        for b in pbm_m {
            remove(&mut bo, b);
        }
        let mut ao = ap.to_vec();
        for a in pap_m.iter().take(u) {
            remove(&mut ao, a);
        }
        let lu = &li[li.len() - 1];
        let di: Vec<Expr> = li.iter().zip(&ki).map(|(l, k)| l - k).collect();

        // We first work out the integrand:
        let s_ = &dummy(Some("s"), &[]);
        let mut integrand = z.pow(s_);
        for b in bm {
            let b = if b.is_Number() && !mod_(b, one).truthy() {
                Expr::integer(rounded(b))
            } else {
                b.clone()
            };
            integrand = integrand * gamma(&(b - s_));
        }
        for a in an {
            integrand = integrand * gamma(&(one - a + s_));
        }
        for b in bq {
            integrand = integrand / gamma(&(one - b + s_));
        }
        for a in ap {
            integrand = integrand / gamma(&(a - s_));
        }

        // Now sum the finitely many residues:
        let integrand = expand_func(&integrand, true);
        for r in 0..index(lu) {
            let resid = residue(&integrand, s_, &(b_ + r));
            res = res - apply_operators(&resid, self.ops, &z_derivative(z));
        }

        // Now the hypergeometric term.
        let au = &(b_ + lu);
        let k = polar_lift(&sign(ao.len() + bo.len() + 1));
        let from_au = |a: &Expr| one + au - a;
        let mut nap: Vec<Expr> = an.iter().chain(ap).map(from_au).collect();
        nap.push(s::one());
        let nbq: Vec<Expr> = bm.iter().chain(bq).map(from_au).collect();

        let hyp = self.hyper(&nap, &nbq, &k, au);

        let mut c = sign_power(lu) / factorial(lu);
        for i in 0..u {
            c = c * (sign_power(&di[i]) / rf(&(lu - &li[i] + 1), &di[i]));
        }
        for a in an {
            c = c * gamma(&(one - a + au));
        }
        for b in &bo {
            c = c * gamma(&(b - au));
        }
        for a in &ao {
            c = c / gamma(&(a - au));
        }
        for b in bq {
            c = c / gamma(&(one - b + au));
        }

        res + c * hyp
    }
}

/// `weight(expr, cond)`.
fn weight(expr: &Expr, cond: &Cond) -> (u8, usize, i64) {
    let c0 = if has_infinity(expr) {
        3
    } else {
        match cond {
            Cond::True => 0,
            Cond::False => 1,
            Cond::When(_) => 2,
        }
    };
    (c0, count_class(expr, "hyper"), count_ops(expr))
}

/// `_meijergexpand(func, z0, allow_hyper, rewrite, place)`.
pub(super) fn expand_meijerg(
    func0: &GFunction,
    z0: &Expr,
    allow_hyper: bool,
    rewrite: Option<&str>,
    place: Option<&Expr>,
) -> Expr {
    // `rewrite or default`
    let rewrite = rewrite.filter(|r| *r != "default" && !r.is_empty());

    // We will play games with analytic continuation - rather use a fresh symbol
    let z = &dummy(Some("z"), &[]);

    let (func, mut ops) = reduce_order_meijer(func0);

    // Try to find a direct formula
    if let Some(f) = MeijerFormulaCollection::new().lookup_origin(&func) {
        ops.extend(devise_plan_meijer(&f.func, &func, z));

        // Now carry out the plan.
        let at_z = |m: &super::matrix::Mat| m.applyfunc(|e| e.subs(&f.z, z));
        let c = apply_operators(&at_z(&f.c), &ops, &derivative_operator(&at_z(&f.m), z));
        let c = c.applyfunc(|e| simp_rational(e, z));
        let r = c.times(&at_z(&f.b));
        return powdenest_polar(&r.entries[0].subs(z, z0));
    }

    // Could not find a direct formula. Trying Slater's theorem.
    let t = &dummy(Some("t"), &[]);
    let inverse_z0 = &(s::one() / z0);
    let (slater1, mut cond1) = Slater {
        an: &func.an,
        bm: &func.bm,
        ap: &func.ap,
        bq: &func.bq,
        ops: &ops,
        t,
        z,
        zfinal: z0,
    }
    .run();

    let tr = |l: &[Expr]| l.iter().map(|x| s::one() - x).collect::<Vec<_>>();
    let ops: Vec<Operator> = ops.iter().map(|op| op.inverted(z, t)).collect();
    let (slater2, cond2) = Slater {
        an: &tr(&func.bm),
        bm: &tr(&func.an),
        ap: &tr(&func.bq),
        bq: &tr(&func.ap),
        ops: &ops,
        t,
        z: t,
        zfinal: inverse_z0,
    }
    .run();

    let slater1 = powdenest_polar(&slater1.subs(z, z0));
    let slater2 = powdenest_polar(&slater2.subs(t, inverse_z0));
    let mut cond2 = cond2.subs(t, &(s::one() / z));

    // `(re(m.nu) < -1) is not False` is always true: a comparison of SymPy
    // objects gives S.false, never False.
    let delta = func.delta();
    let connected = delta.is_positive() == Some(true)
        || is_zero(&delta)
            && func.ap.len() + func.an.len() == func.bq.len() + func.bm.len()
            && polar_lift(z0) == polar_lift(&s::one());
    if connected {
        // The condition delta > 0 means that the convergence region is
        // connected. Any expression we find can be continued analytically
        // to the entire convergence region.
        // The conditions delta==0, p==q, re(nu) < -1 imply that G is
        // continuous on the positive reals, so the values at z=1 agree.
        if cond1 != Cond::False {
            cond1 = Cond::True;
        }
        if cond2 != Cond::False {
            cond2 = Cond::True;
        }
    }

    let rewritten = |e: &Expr, cond: &Cond| {
        let default = if *cond == Cond::True {
            "nonrep"
        } else {
            "nonrepsmall"
        };
        e.rewrite(rewrite.unwrap_or(default))
    };
    let slater1 = rewritten(&slater1, &cond1);
    let slater2 = rewritten(&slater2, &cond2);

    if cond1 != Cond::False && cond2 != Cond::False {
        // If one condition is False, there is no choice.
        if place.is_some_and(is_zero) {
            cond2 = Cond::False;
        }
        if place == Some(&s::complex_infinity()) {
            cond1 = Cond::False;
        }
    }

    let cond1 = cond1.subs(z, z0);
    let cond2 = cond2.subs(z, z0);

    let w1 = weight(&slater1, &cond1);
    let w2 = weight(&slater2, &cond2);
    let least = w1.min(w2);
    // min(w1, w2) <= (0, 1, oo)
    if least.0 == 0 && least.1 <= 1 {
        return if w1 < w2 { slater1 } else { slater2 };
    }
    let pieces = || {
        piecewise(vec![
            (slater1.clone(), cond1.to_expr()),
            (slater2.clone(), cond2.to_expr()),
            (func0.call(z0), s::true_()),
        ])
    };
    if w1.0.max(w2.0) <= 1 && w1.1.max(w2.1) <= 1 {
        return pieces();
    }

    // We couldn't find an expression without hypergeometric functions.
    let r = pieces();
    if !has_class(&r, "hyper") || allow_hyper {
        return r;
    }
    func0.call(z0)
}
