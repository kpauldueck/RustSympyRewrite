//! The helper functions of `meijerint`.

use rsympy_num::HashSet;
use std::sync::LazyLock;

use rsympy_num::Int;

use super::gfun::{G, meijerg};
use crate::basic::{Pattern, atoms};
use crate::compare::{class_key, py_sort_by};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expand::{expand_mul, expand_power_base};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::complexes::{polarify, unpolarify};
use crate::functions::piecewise::piecewise_fold;
use crate::generated::{ClassId as C, Tag};
use crate::integrals::hooks;
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::powsimp::{Combine, powsimp};
use crate::symbol::{dummy, dummy_with_index, wild_with};

/// `x in e.free_symbols`.
pub(super) fn has_free(e: &Expr, x: &Expr) -> bool {
    e.free_symbols().contains(x)
}

/// `_has(res, *f)`: whether `res` has one of
/// them; in the case of Piecewise, whether *all* pieces do.
pub(super) fn has(res: &Expr, f: &[C]) -> bool {
    let f: Vec<_> = f.iter().copied().map(Pattern::Class).collect();
    let res = piecewise_fold(res, Some(true));
    if res.is_Piecewise() {
        // (each piece is an ExprCondPair)
        return res.args().iter().all(|i| {
            if i.has_cls(C::Piecewise) {
                not_ported("meijerint._has of a nested Piecewise");
            }
            crate::basic::has(i, &f)
        });
    }
    crate::basic::has(&res, &f)
}

/// `_mytype(f, x)`: a hashable entity describing the type of f.
pub fn mytype(f: &Expr, x: &Expr) -> Vec<Pattern> {
    if !has_free(f, x) {
        return Vec::new();
    }
    if f.is_Function() {
        return vec![Pattern::type_of(f)];
    }
    // (the class key of a function class can be read off its objects)
    type Keyed = ((i32, i32, String), Pattern);
    fn collect(f: &Expr, x: &Expr, out: &mut Vec<Keyed>) {
        if !has_free(f, x) {
        } else if f.is_Function() {
            out.push((class_key(f), Pattern::type_of(f)));
        } else {
            // (sorting in each node and then in the whole is a stable sort
            // of the whole)
            for a in f.args() {
                collect(a, x, out);
            }
        }
    }
    let mut types = Vec::new();
    collect(f, x, &mut types);
    py_sort_by(&mut types, |(a, _), (b, _)| a < b);
    types.into_iter().map(|(_, t)| t).collect()
}

/// `_get_coeff_exp(expr, x)`: when `expr` is known to be of the form
/// `c*x**b`, with c and/or b possibly 1, return c, b. The error is the
/// message of a `_CoeffExpValueError`.
pub fn try_get_coeff_exp(expr: &Expr, x: &Expr) -> Result<(Expr, Expr), String> {
    let e = expand_power_base(&powsimp(expr, Combine::All), true, false);
    let (c, m) = e.as_coeff_mul_deps(&[Pattern::Expr(x.clone())]);
    let m = match m.as_slice() {
        [] => return Ok((c, s::zero())),
        [m] => m,
        _ => raise(ErrorKind::ValueError, "too many values to unpack"),
    };
    if m.is_Pow() {
        if m.arg(0) != x {
            return Err("expr not of form a*x**b".to_string());
        }
        Ok((c, m.arg(1).clone()))
    } else if m == x {
        Ok((c, s::one()))
    } else {
        Err(format!("expr not of form a*x**b: {expr}"))
    }
}

/// `_get_coeff_exp(expr, x)`, raising `_CoeffExpValueError`.
pub fn get_coeff_exp(expr: &Expr, x: &Expr) -> (Expr, Expr) {
    try_get_coeff_exp(expr, x).unwrap_or_else(|m| raise(ErrorKind::CoeffExpValueError, m))
}

/// `_exponents(expr, x)`: the exponents of `x` (not including zero) in
/// `expr`, a set in SymPy.
pub fn exponents(expr: &Expr, x: &Expr) -> Vec<Expr> {
    fn walk(expr: &Expr, x: &Expr, res: &mut Vec<Expr>) {
        let mut add = |e: Expr| {
            if !res.contains(&e) {
                res.push(e);
            }
        };
        if expr == x {
            add(s::one());
        } else if expr.is_Pow() && expr.arg(0) == x {
            add(expr.arg(1).clone());
        } else {
            for argument in expr.args() {
                walk(argument, x, res);
            }
        }
    }
    let mut res = Vec::new();
    walk(expr, x, &mut res);
    res
}

/// `_functions(expr, x)`: the types of functions in expr, to estimate the
/// complexity; a set in SymPy.
pub fn functions(expr: &Expr, x: &Expr) -> Vec<Pattern> {
    let mut out = Vec::new();
    for e in atoms(expr, &[Pattern::Tag(Tag::Function)]) {
        let t = Pattern::type_of(&e);
        if has_free(&e, x) && !out.contains(&t) {
            out.push(t);
        }
    }
    out
}

/// `_find_splitting_points(expr, x)`: numbers `a` such that a linear
/// substitution `x -> x + a` would (hopefully) simplify expr; a set in
/// SymPy.
pub fn find_splitting_points(expr: &Expr, x: &Expr) -> Vec<Expr> {
    let wild = |n: &str| wild_with(n, vec![Pattern::Expr(x.clone())], vec![], &[]);
    let (p, q) = (wild("p"), wild("q"));
    let pattern = &p * x + &q;

    let mut innermost: Vec<Expr> = Vec::new();
    let mut compute_innermost = |expr: &Expr| -> bool {
        if !expr.is_a(Tag::Expr) {
            return false;
        }
        if let Some(m) = expr.match_(&pattern)
            && let Some(mp) = m.get(&p).filter(|mp| **mp != s::zero())
        {
            let a = ops::div(&ops::neg(m.get(&q).expect("matched")), mp);
            if !innermost.contains(&a) {
                innermost.push(a);
            }
            return false;
        }
        !expr.is_Atom()
    };
    fn walk(expr: &Expr, f: &mut dyn FnMut(&Expr) -> bool) {
        if f(expr) {
            for argument in expr.args() {
                walk(argument, f);
            }
        }
    }
    walk(expr, &mut compute_innermost);
    innermost
}

/// `_split_mul(f, x)`: splits `f` into fac, po, g, where fac is a constant
/// factor, `po = x**s` for some s independent of x, and g is "the rest".
pub fn split_mul(f: &Expr, x: &Expr) -> (Expr, Expr, Expr) {
    let (mut fac, mut po, mut g) = (s::one(), s::one(), s::one());
    let f = expand_power_base(f, true, false);
    let deps = [Pattern::Expr(x.clone())];

    for a in f.mul_args() {
        if a == *x {
            po = po * x;
        } else if !has_free(&a, x) {
            fac = fac * a;
        } else {
            if a.is_Pow() && !has_free(a.arg(1), x) {
                let is_x = |t: &[Expr]| t.len() == 1 && t[0] == *x;
                let (mut c, mut t) = a.arg(0).as_coeff_mul_deps(&deps);
                if !is_x(&t) {
                    (c, t) = expand_mul(a.arg(0), true).as_coeff_mul_deps(&deps);
                }
                if is_x(&t) {
                    po = po * x.pow(a.arg(1));
                    let (c, _) = polarify(&c.pow(a.arg(1)), false, false);
                    fac = fac * unpolarify(&c, false);
                    continue;
                }
            }
            g = g * a;
        }
    }
    (fac, po, g)
}

/// `_mul_args(f)`: a list `L` such that `Mul(*L) == f`.
///
/// If `f` is not a `Mul` or `Pow`, `L=[f]`. If `f=g**n` for an integer
/// `n`, `L=[g]*n`. If `f` is a `Mul`, `L` comes from applying `_mul_args`
/// to all factors of `f`.
pub fn mul_args(f: &Expr) -> Vec<Expr> {
    let mut gs = Vec::new();
    for g in f.mul_args() {
        if g.is_Pow() && g.arg(1).is_Integer() {
            let mut n = g.arg(1).p();
            let mut base = g.arg(0).clone();
            if n.is_negative() {
                n = -n;
                base = ops::reflected::div(&s::one(), &base);
            }
            let Some(n) = n.as_i64().filter(|n| *n < 1 << 16) else {
                not_ported("meijerint._mul_args of a huge power");
            };
            gs.extend(rsympy_num::limit::repeated(base, n as usize));
        } else {
            gs.push(g);
        }
    }
    gs
}

/// `multiset_partitions(gs, 2)`: the ways to split a list of at least
/// three items into two parts.
fn two_part_partitions(gs: &[Expr]) -> Vec<(Vec<Expr>, Vec<Expr>)> {
    let has_variety = gs[1..].iter().any(|g| *g != gs[0]);
    if !has_variety {
        // Only one component, repeated n times: the partitions of n into
        // two parts, the smaller first. (Their order does not matter to
        // the caller, who sorts them.)
        let n = gs.len();
        let part = |k: usize| vec![gs[0].clone(); k];
        return (1..=n / 2).map(|k| (part(k), part(n - k))).collect();
    }
    let multiset = crate::compare::ordered(gs.to_vec());
    let mut elements: Vec<(Expr, usize)> = Vec::new();
    for g in multiset {
        match elements.last_mut() {
            Some((e, n)) if *e == g => *n += 1,
            _ => elements.push((g, 1)),
        }
    }
    // Every split is a vector of multiplicities, the first part having the
    // lexicographically larger one (without repeated items: the part with
    // the first item).
    if elements.iter().map(|(_, n)| *n).sum::<usize>() > 20 {
        not_ported("meijerint._mul_as_two_parts of a product this long");
    }
    let mut out = Vec::new();
    let mut first: Vec<usize> = elements.iter().map(|(_, n)| *n).collect();
    loop {
        // the next smaller vector
        let mut i = first.len();
        loop {
            i -= 1;
            if first[i] > 0 {
                first[i] -= 1;
                for (f, (_, n)) in first[i + 1..].iter_mut().zip(&elements[i + 1..]) {
                    *f = *n;
                }
                break;
            }
        }
        let second: Vec<usize> = elements
            .iter()
            .zip(&first)
            .map(|((_, n), f)| n - f)
            .collect();
        if first < second {
            return out;
        }
        let part = |v: &[usize]| {
            let items = elements.iter().zip(v);
            items
                .flat_map(|((e, _), k)| rsympy_num::limit::repeated(e.clone(), *k))
                .collect()
        };
        out.push((part(&first), part(&second)));
    }
}

/// `_mul_as_two_parts(f)`: all the ways to split `f` into a product of two
/// terms; `None` on failure. The order of more than one way is not
/// SymPy's; the callers sort them.
pub fn mul_as_two_parts(f: &Expr) -> Option<Vec<(Expr, Expr)>> {
    let gs = mul_args(f);
    match gs.as_slice() {
        [] | [_] => None,
        [a, b] => Some(vec![(a.clone(), b.clone())]),
        _ => Some(
            two_part_partitions(&gs)
                .into_iter()
                .map(|(x, y)| (mul(x), mul(y)))
                .collect(),
        ),
    }
}

/// `_inflate_g(g, n)`: C, h such that h is a G function of argument
/// `z**n` and `g = C*h`.
pub fn inflate_g(g: &Expr, n: &Int) -> (Expr, Expr) {
    let g = G::of(g);
    // See: [L, page 150, equation (5)]
    let count = match n.as_i64() {
        Some(n) if (1..1 << 12).contains(&n) => n,
        _ => not_ported("meijerint._inflate_g by a huge number"),
    };
    let ne = Expr::integer(n.clone());
    // (a1, .., ak) -> (a1/n, (a1+1)/n, ..., (ak + n-1)/n)
    let inflate = |params: &[Expr]| -> Vec<Expr> {
        let ne = &ne;
        params
            .iter()
            .flat_map(|a| (0..count).map(move |i| (a + i) / ne))
            .collect()
    };
    let v = Expr::integer(g.ap().len() as i64 - g.bq().len() as i64);
    let mut c = ne.pow(&(g.nu() + 1 + &v / 2));
    c = c / (Expr::integer(2) * s::pi()).pow(&((&ne - 1) * g.delta()));
    let argument = g.argument.pow(&ne) * ne.pow(&(&ne * &v));
    let h = meijerg(
        inflate(&g.an),
        inflate(&g.aother),
        inflate(&g.bm),
        inflate(&g.bother),
        argument,
    );
    (c, h)
}

/// `_flip_g(g)`: turns the G function into one of inverse argument (i.e.
/// `G(1/x) -> G'(x)`).
pub fn flip_g(g: &Expr) -> Expr {
    // See [L], section 5.2
    let g = G::of(g);
    let tr = |l: &[Expr]| l.iter().map(|a| s::one() - a).collect();
    meijerg(
        tr(&g.bm),
        tr(&g.bother),
        tr(&g.an),
        tr(&g.aother),
        ops::reflected::div(&s::one(), &g.argument),
    )
}

/// `_inflate_fox_h(g, a)`.
///
/// Let d denote the integrand in the definition of the G function `g`.
/// Consider the function H which is defined in the same way, but with
/// integrand `d/Gamma(a*s)` (contour conventions as usual).
///
/// If `a` is rational, the function H can be written as `C*G`, for a
/// constant C and a G-function G. This function returns C, G.
pub fn inflate_fox_h(g: &Expr, a: &Expr) -> (Expr, Expr) {
    if ops::lt(a, &s::zero()).truthy() {
        return inflate_fox_h(&flip_g(g), &ops::neg(a));
    }
    if !a.is_Rational() {
        raise(ErrorKind::AttributeError, "no attribute 'p'");
    }
    let (pi, p) = (a.p(), Expr::integer(a.p()));
    let two_pi = Expr::integer(2) * s::pi();
    // We use the substitution s->qs, i.e. inflate g by q. We are left with
    // an extra factor of Gamma(p*s), for which we use Gauss' multiplication
    // theorem.
    let (d, g) = inflate_g(g, &a.q());
    let g = G::of(&g);
    let d = d / (two_pi.pow(&((s::one() - &p) / 2)) * p.pow(&Expr::rational(-1, 2)));
    let z = &g.argument / p.pow(&p);
    let Some(count) = pi.as_i64().filter(|n| *n < 1 << 12) else {
        not_ported("meijerint._inflate_fox_h by a huge number");
    };
    let bs = (0..count).map(|n| Expr::integer(n + 1) / &p);
    let bother = g.bother.iter().cloned().chain(bs).collect();
    (d, meijerg(g.an, g.aother, g.bm, bother, z))
}

/// The dummies of `_dummy_(name, token)`, made once: their indices differ
/// from every other Dummy's.
pub(super) struct Dummies {
    /// `_dummy_('s', 'rewrite-single')`
    pub rewrite_s: Expr,
    /// `_dummy_('a', 'rewrite-single')`
    pub rewrite_a: Expr,
    /// `_dummy_('t', 'meijerint-indefinite')`
    pub indefinite_t: Expr,
    /// `_dummy_('x', 'meijerint-definite2', positive=True)`
    pub definite_x: Expr,
}

const DUMMY_INDEX: u64 = i64::MAX as u64 - 12;

pub(super) static DUMMIES: LazyLock<Dummies> = LazyLock::new(|| Dummies {
    rewrite_s: dummy_with_index("s", DUMMY_INDEX, &[]),
    rewrite_a: dummy_with_index("a", DUMMY_INDEX, &[]),
    indefinite_t: dummy_with_index("t", DUMMY_INDEX, &[]),
    definite_x: dummy_with_index("x", DUMMY_INDEX, &[(Fact::Positive, true)]),
});

/// `_dummy(name, token, expr, **kwargs)`: `d`, or a new Dummy when it is
/// already in expr.
pub(super) fn fresh_dummy(d: &Expr, expr: &Expr, assumptions: &[(Fact, bool)]) -> Expr {
    if has_free(expr, d) {
        dummy(d.name(), assumptions)
    } else {
        d.clone()
    }
}

/// `_is_analytic(f, x)`: check if f(x), when expressed using G functions
/// on the positive reals, will in fact agree with the G functions almost
/// everywhere.
pub fn is_analytic(f: &Expr, x: &Expr) -> bool {
    let types = [Pattern::Class(C::Heaviside), Pattern::Class(C::Abs)];
    !atoms(f, &types).iter().any(|e| has_free(e, x))
}

/// `collect(factor_terms(e), e.atoms(exp))`. (`atoms` is a set: the result
/// must not depend on its order.)
pub(super) fn collect_exps(e: &Expr) -> Expr {
    let exps = atoms(e, &[Pattern::Class(C::Exp)]);
    let terms = crate::exprtools::factor_terms(e, false, false, false, true);
    if exps.is_empty() {
        return crate::simptools::collect(&terms, &[], None, false);
    }
    let result = hooks::collect_exps(&terms, &exps);
    let n = exps.len();
    if n > 1 {
        // every order of up to three; else the rotations, both ways round
        let mut orders: Vec<Vec<Expr>> = Vec::new();
        for i in 0..n {
            let mut o = exps.clone();
            o.rotate_left(i);
            orders.push(o.clone());
            o.reverse();
            orders.push(o);
        }
        let mut seen: HashSet<Vec<Expr>> = HashSet::from_iter([exps]);
        for o in orders {
            if seen.insert(o.clone()) && hooks::collect_exps(&terms, &o) != result {
                not_ported("collect in an order that depends on the hash seed");
            }
        }
    }
    result
}

/// `_rewrite_hyperbolics_as_exp(expr)`.
pub(super) fn rewrite_hyperbolics_as_exp(expr: &Expr) -> Expr {
    let rule = atoms(expr, &[Pattern::Tag(Tag::HyperbolicFunction)])
        .into_iter()
        .map(|h| {
            let e = h.rewrite("exp");
            (h, e)
        })
        .collect();
    expr.xreplace(&rule)
}
