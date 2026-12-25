//! The reductions: `canonical_representation`, `hermite_reduce`,
//! `polynomial_reduce`, `residue_reduce`, `laurent_series` and what uses it.

use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::numbers::s;
use crate::ops;
use crate::polys::options::Options;
use crate::polys::poly::{Poly, PolyOr};
use crate::polys::polytools::{self as pt, cancel};
use crate::polys::polyutils::Rep;
use crate::symbol::{dummy, symbol};

use super::extension::{
    DifferentialExtension, PolyLike, as_poly_with, derivation, derivation_basic,
    derivation_basic_with, derivation_with, frac_in, gcdex_diophantine, inverses, must_poly,
    no_poly, poly_int, poly_of, splitfactor,
};
use crate::polys::rootoftools;

/// A fraction `(fa, fd)`.
pub type Frac = (Poly, Poly);

fn one(t: &Expr) -> &[Expr] {
    std::slice::from_ref(t)
}

/// `Poly(p, t, field=True)`.
fn poly_field<P: PolyLike>(p: &P, t: &Expr) -> Poly {
    let opt = Options {
        field: Some(true),
        ..Options::with_gens(one(t))
    };
    p.make_poly(&opt.done())
}

/// `Poly(p.LC(), t)` after `p.as_poly(t)`.
fn lead(p: &Poly, t: &Expr) -> Expr {
    must_poly(p, one(t)).lc()
}

/// `a.mul(l), d.mul(l)` for `l = Poly(1/d.LC(), DE.t)`: `d` made monic.
fn monic_pair(a: &Poly, d: &Poly, t: &Expr) -> Frac {
    let l = poly_of(&ops::div(&s::one(), &d.lc()), t);
    (a.mul(&l), d.mul(&l))
}

/// `polytools.gcd(f, g, *gens)` of polynomials and expressions.
fn gcd(f: &Expr, g: &Expr, gens: &[Expr]) -> PolyOr {
    pt::gcd(f, g, &Options::with_gens(gens)).0
}

/// Factors and their multiplicities, the normal and the special ones.
pub type Split = (Vec<(Poly, i64)>, Vec<(Poly, i64)>);

/// `splitfactor_sqf(p, DE, coefficientD=coefficient_d, z=z, basic=basic)`:
/// the splitting square-free factorization.
pub fn splitfactor_sqf(
    p: &Poly,
    de: &DifferentialExtension,
    coefficient_d: bool,
    z: Option<&Expr>,
    basic: bool,
) -> Split {
    let t = de.t();
    let kkinv = match z {
        Some(z) => vec![z.clone()],
        None => field_gens(de),
    };
    let p_sqf = p.sqf_list_include(false);
    if p.rep.is_zero() {
        return (vec![(p.clone(), 1)], vec![]);
    }
    let (mut special, mut normal) = (vec![], vec![]);
    for (pi, i) in p_sqf {
        let dpi = if basic {
            must_poly(&derivation_basic_with(&pi, de, coefficient_d), &kkinv)
        } else {
            must_poly(&derivation_with(&pi, de, coefficient_d), &kkinv)
        };
        let si = must_poly(&must_poly(&pi, &kkinv).gcd(&dpi), one(t));
        let pi = poly_of(&pi, t);
        let ni = pi.exquo(&si, true);
        if !si.rep.is_one() {
            special.push((si, i));
        }
        if !ni.rep.is_one() {
            normal.push((ni, i));
        }
    }
    (normal, special)
}

/// `[1/x for x in DE.T[:DE.level]] + DE.T[:DE.level]`.
fn field_gens(de: &DifferentialExtension) -> Vec<Expr> {
    let mut v = inverses(de);
    v.extend(de.below().iter().cloned());
    v
}

/// `canonical_representation(a, d, DE)`: `(f_p, f_s, f_n)`.
pub fn canonical_representation(
    a: &Poly,
    d: &Poly,
    de: &DifferentialExtension,
) -> (Poly, Frac, Frac) {
    let t = de.t();
    // Make d monic
    let (a, d) = monic_pair(a, d, t);

    let (q, r) = a.div(&d, true);
    let (dn, ds) = splitfactor(&d, de);

    let (b, c) = gcdex_diophantine(
        &must_poly(&dn, one(t)),
        &must_poly(&ds, one(t)),
        &must_poly(&r, one(t)),
    );
    let (b, c) = (must_poly(&b, one(t)), must_poly(&c, one(t)));
    (q, (b, ds), (c, dn))
}

/// `hermite_reduce(a, d, DE)`: Mack's linear version, `(g, h, r)`.
pub fn hermite_reduce(a: &Poly, d: &Poly, de: &DifferentialExtension) -> (Frac, Frac, Frac) {
    let t = de.t();
    // Make d monic
    let (a, d) = monic_pair(a, d, t);

    let (fp, fs, (a, d)) = canonical_representation(&a, &d, de);
    let (mut a, d) = monic_pair(&a, &d, t);

    let mut ga = poly_int(0, t);
    let mut gd = poly_int(1, t);

    let dd = derivation(&d, de);
    let mut dm = must_poly(&d.to_field().gcd(&dd.to_field()), one(t));
    let (ds, _) = d.div(&dm, true);

    while dm.degree(dm.level_of(t)).is_some_and(|n| n > 0) {
        let ddm = derivation(&dm, de);
        let dm2 = dm.to_field().gcd(&ddm.to_field());
        let (dms, _) = dm.div(&dm2, true);
        let ds_ddm = ds.mul(&ddm);
        let (ds_ddm_dm, _) = ds_ddm.div(&dm, true);

        let (b, c) = gcdex_diophantine(
            &must_poly(&ds_ddm_dm, one(t)).neg(),
            &must_poly(&dms, one(t)),
            &must_poly(&a, one(t)),
        );
        let (b, c) = (must_poly(&b, one(t)), must_poly(&c, one(t)));

        let db = must_poly(&derivation(&b, de), one(t));
        let (ds_dms, _) = ds.div(&dms, true);
        a = c.sub(&must_poly(&db.mul(&ds_dms), one(t)));

        ga = ga.mul(&dm).add(&b.mul(&gd));
        gd = gd.mul(&dm);
        (ga, gd) = ga.cancel_include(&gd);
        dm = dm2;
    }

    let (q, r) = a.div(&ds, true);
    let g = ga.cancel_include(&gd);

    let h = r.cancel_include(&ds);
    let rra = q.mul(&fs.1).add(&fp.mul(&fs.1)).add(&fs.0);
    let r = rra.cancel_include(&fs.1);
    (g, h, r)
}

/// `polynomial_reduce(p, DE)`: `(q, r)` with `p = Dq + r` and
/// `deg(r) < deg_t(Dt)`.
pub fn polynomial_reduce(p: &Poly, de: &DifferentialExtension) -> (Poly, Poly) {
    let t = de.t();
    let d = de.d();
    let dt = d.degree(d.level_of(t));
    let mut p = p.clone();
    let mut q = poly_int(0, t);
    while p.degree(p.level_of(t)) >= dt {
        let (Some(n), Some(dt)) = (p.degree(p.level_of(t)), dt) else {
            raise(ErrorKind::ValueError, "a zero derivation");
        };
        let m = n - dt + 1;
        let c = ops::div(&lead(&p, t), &ops::mul(&Expr::integer(m), &d.lc()));
        let q0 = poly_of(&t.powi(m), t).mul(&poly_of(&c, t));
        q = q.add(&q0);
        p = p.sub(&derivation(&q0, de));
    }
    (q, p)
}

/// `RootSum(poly, Lambda(var, expr), quadratic=quadratic)`.
pub(crate) fn root_sum(poly: &Poly, var: &Expr, expr: &Expr, quadratic: bool) -> Expr {
    let func = |_: &Expr| crate::functions::lambda::lambda(var, expr);
    rootoftools::root_sum(&poly.expr(), Some(&func), None, true, quadratic)
}

/// `polytools.real_roots(f)`.
fn real_roots(f: &Poly) -> Vec<Expr> {
    f.real_roots(true)
}

/// `laurent_series(a, d, F, n, DE)`: `None` for the `0` SymPy returns when
/// `F` is constant.
pub fn laurent_series(
    a: &Poly,
    d: &Poly,
    f: &Poly,
    n: i64,
    de: &DifferentialExtension,
) -> Option<(Poly, Poly, Vec<Poly>)> {
    if f.degree(0) == Some(0) {
        return None;
    }
    let t = de.t();
    let zs = {
        let z = symbol("z");
        let more = (0..n).map(|i| dummy(Some(&format!("z{i}")), &[]));
        std::iter::once(z).chain(more).collect::<Vec<Expr>>()
    };
    let z = &zs[0];
    let mut delta_a = poly_int(0, t);
    let mut delta_d = poly_int(1, t);

    let e = d.quo(&f.pow(n), true);
    let (mut ha, mut hd) = (a.clone(), e.mul(&poly_of(&z.powi(n), t)));
    let df = derivation(f, de);
    let (b, _) = gcdex_diophantine(&e, f, &poly_int(1, t));
    let (c, _) = gcdex_diophantine(&df, f, &poly_int(1, t));

    // initialization
    let mut f_store = f.clone();
    let (mut v, mut de_d_list, mut h_list) = (vec![], vec![], vec![]);
    for j in 0..n {
        // jth derivative of z would be substituted with dfnth/(j+1)
        // where dfnth =(d^n)f/(dx)^n
        f_store = derivation(&f_store, de);
        v.push(ops::div(&f_store.as_expr(), &Expr::integer(j + 1)));
        let j = j as usize;
        de_d_list.push(poly_of(&zs[j + 1], &zs[j]));
    }

    let de_new = DifferentialExtension::from_derivations(de_d_list); // a differential indeterminate
    for j in 0..n {
        let zeha = poly_of(&z.powi(n + j), t).mul(&e.pow(j + 1)).mul(&ha);
        let (pa, pd) = cancel_polys(&zeha, &hd);
        let mut q = pa.quo(&pd, true).into_expr();
        for i in 0..=j as usize {
            q = q.subs(&zs[i], &v[i]);
        }
        let part = |x: &Poly, y: &Poly, de: &DifferentialExtension| {
            x.mul(&must_poly(&derivation_basic(y, de), one(t)))
        };
        let dha = part(&hd, &ha, de)
            .add(&part(&ha, &hd, de))
            .add(&part(&hd, &ha, &de_new))
            .add(&part(&ha, &hd, &de_new));
        let dhd = poly_int(j + 1, t).mul(&hd.pow(2));
        (ha, hd) = (dha, dhd);

        let (ff, _) = match gcd(&f.expr(), &q, &[]) {
            PolyOr::Poly(g) => f.div(&g, true),
            PolyOr::Expr(g) => {
                let u = f.unify_expr(&g);
                f.div(&u.per(u.g.clone().into_owned()), true)
            }
        };
        let (f_stara, f_stard) = frac_in(&ff, t);
        if f_stara.degree(0).unwrap_or(-1) - f_stard.degree(0).unwrap_or(0) > 0 {
            let qbc = poly_of(&q, t).mul(&b.pow(1 + j)).mul(&c.pow(n + j));
            h_list.push(qbc.clone());
            let h = qbc.mul(&f_stard).rem(&f_stara, true);
            for alpha in real_roots(&f_stara) {
                let p = poly_of(&ops::sub(t, &alpha).powi(n - j), t);
                delta_a = delta_a
                    .mul(&p)
                    .add(&poly_of(&h.eval(0, &alpha).as_expr(), t));
                delta_d = delta_d.mul(&p);
            }
        }
    }
    Some((delta_a, delta_d, h_list))
}

/// `cancel((p, q))[1:]` for two polynomials.
fn cancel_polys(p: &Poly, q: &Poly) -> Frac {
    let ((_, a, b, _), _) = pt::cancel_pair(&p.expr(), &q.expr(), &Options::default());
    let back = |e: &Expr| Poly::with_domain(e, &p.gens, p.dom());
    (back(&a), back(&b))
}

/// `recognize_derivative(a, d, DE, z=z)`: whether `a/d` is the derivative of
/// a rational function.
pub fn recognize_derivative(
    a: &Poly,
    d: &Poly,
    de: &DifferentialExtension,
    z: Option<&Expr>,
) -> bool {
    let (a, d) = a.cancel_include(d);
    let (_, r) = a.div(&d, true);
    let (_, sp) = splitfactor_sqf(&d, de, true, z, false);

    // (`g is not d` is so for every new polynomial: the first special
    // factor decides)
    if let Some((f, _)) = sp.first() {
        let Some((_, _, h)) = laurent_series(&r, &d, f, 1, de) else {
            raise(
                ErrorKind::TypeError,
                "cannot unpack non-iterable int object",
            );
        };
        let Some(h) = h.last() else {
            raise(ErrorKind::IndexError, "list index out of range");
        };
        let g = gcd(&d.expr(), &h.expr(), &[]).node();
        must_poly(&g, &[]);
        return false;
    }
    true
}

/// `r` of `d.resultant(q, includePRS=True)` as a polynomial in `z`.
fn resultant_in(r: &PolyOr, z: &Expr) -> Poly {
    poly_of(&r.node(), z)
}

/// `recognize_log_derivative(a, d, DE, z=z)`: whether `a/d` is `Dv/v` for a
/// `v` in `K(x)`.
pub fn recognize_log_derivative(
    a: &Poly,
    d: &Poly,
    de: &DifferentialExtension,
    z: Option<&Expr>,
) -> bool {
    let t = de.t();
    let z = &z.map_or_else(|| dummy(Some("z"), &[]), Expr::clone);
    let (a, d) = a.cancel_include(d);
    let (_, a) = a.div(&d, true);

    let pz = poly_of(z, t);
    let dd = derivation(&d, de);
    let q = a.sub(&pz.mul(&dd));
    let (r, _) = d.resultant_prs(&q);
    let r = resultant_in(&r, z);
    let (_, sp) = splitfactor_sqf(&r, de, true, Some(z), false);

    // TODO also consider the complex roots which should
    // turn the flag false
    sp.iter()
        .flat_map(|(s, _)| real_roots(&must_poly(s, one(z))))
        .all(|i| i.is_Integer())
}

/// `residue_reduce(a, d, DE, z=z, invert=invert)`: the logarithmic part
/// `[(s_i, S_i), ...]`, and whether what is left can be elementary.
pub fn residue_reduce(
    a: &Poly,
    d: &Poly,
    de: &DifferentialExtension,
    z: Option<&Expr>,
    invert: bool,
) -> (Vec<Frac>, bool) {
    let t = de.t();
    let z = &z.map_or_else(|| dummy(Some("z"), &[]), Expr::clone);
    let (a, d) = a.cancel_include(d);
    let inv = ops::div(&s::one(), &d.lc());
    let a = a.to_field().mul_ground_expr(&inv);
    let d = d.to_field().mul_ground_expr(&inv);
    let kkinv = field_gens(de);

    if a.rep.is_zero() {
        return (vec![], true);
    }
    let (_, a) = a.div(&d, true);

    let pz = poly_of(z, t);

    let dd = derivation(&d, de);
    let q = a.sub(&pz.mul(&dd));

    let n = d.degree(d.level_of(t));
    let (r, prs) = if dd.degree(dd.level_of(t)) <= n {
        d.resultant_prs(&q)
    } else {
        q.resultant_prs(&d)
    };

    let mut h_out: Vec<Frac> = vec![];
    let r = resultant_in(&r, z);
    let (np, sp) = splitfactor_sqf(&r, de, true, Some(z), false);

    for (s, i) in sp {
        if Some(i) == n {
            h_out.push((poly_of(&s, z).monic(true), d.clone()));
            continue;
        }
        // (R_map: the last of each degree)
        let Some(h) = prs.iter().rev().find(|p| p.degree(0) == Some(i)) else {
            continue;
        };
        let mut h = h.clone();
        let h_lc = poly_field(&lead(&h, t), t);
        for (a, j) in h_lc.sqf_list_include(true) {
            let g = gcd(&a.expr(), &s.pow(j).into_expr(), &kkinv).node();
            h = poly_field(&h, t).exquo(&poly_of(&g, t), true);
        }

        let s = poly_of(&s, z).monic(true);

        if invert {
            h = inverted(&h, &s, t, z);
        }
        h_out.push((s, h));
    }

    let b = !np.iter().any(|(i, _)| {
        let i = cancel(&i.as_expr());
        i.has(t) || i.has(z)
    });
    (h_out, b)
}

/// `h` divided by its leading coefficient modulo `s`.
fn inverted(h: &Poly, s: &Poly, t: &Expr, z: &Expr) -> Poly {
    let opt = |gens: &[Expr], expand| {
        Options {
            field: Some(true),
            expand,
            ..Options::with_gens(gens)
        }
        .done()
    };
    let h_lc = lead(h, t).make_poly(&opt(one(t), Some(false)));
    let h_lc = as_poly_with(&h_lc, &opt(one(z), None)).unwrap_or_else(|| no_poly());
    let inv = h_lc.invert(s, true);
    let mut coeffs = vec![s::one()];
    for coeff in &h.coeffs(None)[1..] {
        let Some(coeff) = super::extension::as_poly(coeff, &inv.gens) else {
            raise(
                ErrorKind::TypeError,
                "unsupported operand type(s) for *: 'Poly' and 'NoneType'",
            );
        };
        let f = inv.mul(&coeff).into_expr();
        let l = match pt::reduced(&f, &[s.expr()], &Options::default()) {
            Ok((_, l, _)) => l,
            Err(e) => e.computation_failed("reduced"),
        };
        coeffs.push(l.as_expr());
    }
    let rep: Rep = h.monoms(None).into_iter().zip(coeffs).collect();
    Poly::from_rep(&rep, &Options::with_gens(one(t)))
}

/// `s = list(zip(reversed(DE.T), reversed([f(DE.x) for f in DE.Tfuncs])))`:
/// the functions behind the variables.
pub fn back_substitution(de: &DifferentialExtension) -> Vec<(Expr, Expr)> {
    let Some(funcs) = &de.tfuncs else {
        raise(ErrorKind::TypeError, "'NoneType' object is not iterable");
    };
    let funcs: Vec<Expr> = funcs
        .iter()
        .map(|f| super::build::apply(f, &de.x))
        .collect();
    de.T.iter()
        .rev()
        .cloned()
        .zip(funcs.into_iter().rev())
        .collect()
}

/// `e.subs(s)` for a list of pairs.
pub(super) fn subs_list(e: &Expr, s: &[(Expr, Expr)]) -> Expr {
    crate::basic::subs(e, crate::basic::SubsArgs::Sequence(s.to_vec()), false)
}

/// `residue_reduce_to_basic(H, DE, z)`.
pub fn residue_reduce_to_basic(h: &[Frac], de: &DifferentialExtension, z: &Expr) -> Expr {
    // TODO: check what Lambda does with RootOf
    let i = dummy(Some("i"), &[]);
    let s = back_substitution(de);
    h.iter().fold(s::zero(), |sum, a| {
        let l = crate::functions::log(&a.1.as_expr()).subs(z, &i);
        let f = ops::mul(&i, &subs_list(&l, &s));
        ops::add(&sum, &root_sum(&must_poly(&a.0, one(z)), &i, &f, false))
    })
}

/// `residue_reduce_derivation(H, DE, z)`: the derivative of what
/// `residue_reduce()` found.
pub fn residue_reduce_derivation(h: &[Frac], de: &DifferentialExtension, z: &Expr) -> Expr {
    // TODO: verify that this is correct for multiple extensions
    let i = dummy(Some("i"), &[]);
    h.iter().fold(s::zero(), |sum, a| {
        let d = derivation(&a.1, de).as_expr().subs(z, &i);
        let f = ops::div(&ops::mul(&i, &d), &a.1.as_expr().subs(z, &i));
        ops::add(&sum, &root_sum(&must_poly(&a.0, one(z)), &i, &f, false))
    })
}
