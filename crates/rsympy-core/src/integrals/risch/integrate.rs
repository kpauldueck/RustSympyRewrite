//! The integration in one extension, and `risch_integrate`.

use crate::error::{ErrorKind, catch_any, raise};
use crate::expr::Expr;
use crate::functions::piecewise::piecewise;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::polys::options::Options;
use crate::polys::poly::Poly;
use crate::polys::polytools::cancel;
use crate::symbol::dummy;

use super::super::engine::{IntegrateHints, integrate_1};
use super::super::prde::limited_integrate;
use super::super::rde::risch_de;
use super::build::BuildOptions;
use super::extension::{
    DifferentialExtension, as_poly_1t, as_poly_with, derivation, frac_in, frac_in_cancel,
    frac_in_field, must_poly, no_poly, poly_has, poly_int, poly_of,
};
use super::reduce::{
    Frac, back_substitution, hermite_reduce, polynomial_reduce, residue_reduce,
    residue_reduce_derivation, residue_reduce_to_basic, subs_list,
};

/// `NonElementaryIntegral(f, x)`.
pub fn non_elementary_integral(f: &Expr, x: &Expr) -> Expr {
    crate::concrete::with_limits(C::NonElementaryIntegral, f, std::slice::from_ref(x))
}

fn one(t: &Expr) -> &[Expr] {
    std::slice::from_ref(t)
}

/// `fa.as_expr()/fd.as_expr()`.
fn quotient(f: &Frac) -> Expr {
    ops::div(&f.0.as_expr(), &f.1.as_expr())
}

/// `try: f() except NonElementaryIntegralException`.
fn elementary<T>(f: impl FnOnce() -> Option<T>) -> Option<T> {
    catch_any(&[ErrorKind::NonElementaryIntegralException], f)
        .ok()
        .flatten()
}

/// `integrate_primitive_polynomial(p, DE)`: `(q, r, b)` with `r = p - Dq`.
pub fn integrate_primitive_polynomial(p: &Poly, de: &DifferentialExtension) -> (Poly, Poly, bool) {
    let t = de.t().clone();
    let mut q = poly_int(0, &t);
    let mut p = p.clone();
    loop {
        if !poly_has(&p, &t) {
            return (q, p, true);
        }
        let dt = frac_in(de.d(), de.gen_at(de.level() - 1));

        // We had better be integrating the lowest extension (x) with
        // ratint().
        let a = p.lc();
        let found = de.decremented(|| {
            let (aa, ad) = frac_in(&a, de.t());
            elementary(|| limited_integrate(&aa, &ad, std::slice::from_ref(&dt), de))
        });
        let Some((b, c)) = found else {
            return (q, p, false);
        };

        let m = super::extension::degree(&p);
        let up = Expr::integer(m + 1);
        let c0 = must_poly(&c[0], one(&t));
        let q0 = c0
            .mul(&poly_of(&ops::div(&ops::pow(&t, &up), &up), &t))
            .add(&must_poly(&quotient(&b), one(&t)).mul(&poly_of(&t.powi(m), &t)));

        p = p.sub(&derivation(&q0, de));
        q = q.add(&q0);
    }
}

/// The part that every method starts with: `g1, h, r` and `g2, b`.
struct Reduced {
    g1: Frac,
    h: Frac,
    r: Frac,
    g2: Vec<Frac>,
    b: bool,
}

fn reduced(a: &Poly, d: &Poly, de: &DifferentialExtension, z: &Expr) -> Reduced {
    let (g1, h, r) = hermite_reduce(a, d, de);
    let (g2, b) = residue_reduce(&h.0, &h.1, de, Some(z), true);
    Reduced { g1, h, r, g2, b }
}

impl Reduced {
    /// `(g1[0]/g1[1] + more).subs(s) + residue_reduce_to_basic(g2, DE, z)`.
    fn elementary_part(
        &self,
        more: Option<&Poly>,
        s: &[(Expr, Expr)],
        de: &DifferentialExtension,
        z: &Expr,
    ) -> Expr {
        let mut g = quotient(&self.g1);
        if let Some(q) = more {
            g = ops::add(&g, &q.as_expr());
        }
        ops::add(&subs_list(&g, s), &residue_reduce_to_basic(&self.g2, de, z))
    }

    /// `a/d - D(g1) - D(g2)`.
    fn rest(&self, a: &Poly, d: &Poly, de: &DifferentialExtension, z: &Expr) -> Expr {
        let dg1 = derivative_of(&self.g1, de);
        let i = ops::sub(&ops::div(&a.as_expr(), &d.as_expr()), &dg1);
        cancel(&ops::sub(&i, &residue_reduce_derivation(&self.g2, de, z)))
    }

    /// `cancel(h[0]/h[1] - D(g2) + r[0]/r[1])`.
    fn polynomial_part(&self, de: &DifferentialExtension, z: &Expr) -> Expr {
        let p = ops::sub(
            &quotient(&self.h),
            &residue_reduce_derivation(&self.g2, de, z),
        );
        cancel(&ops::add(&p, &quotient(&self.r)))
    }
}

/// `(q[1]*D(q[0]) - q[0]*D(q[1])).as_expr()/(q[1]**2).as_expr()`.
fn derivative_of(q: &Frac, de: &DifferentialExtension) -> Expr {
    let top =
        q.1.mul(&derivation(&q.0, de))
            .sub(&q.0.mul(&derivation(&q.1, de)));
    ops::div(&top.as_expr(), &q.1.pow(2).as_expr())
}

fn or_dummy(z: Option<&Expr>) -> Expr {
    z.map_or_else(|| dummy(Some("z"), &[]), Expr::clone)
}

/// `integrate_primitive(a, d, DE, z=z)`: `(g, i, b)`.
pub fn integrate_primitive(
    a: &Poly,
    d: &Poly,
    de: &DifferentialExtension,
    z: Option<&Expr>,
) -> (Expr, Expr, bool) {
    // XXX: a and d must be canceled, or this might return incorrect results
    let z = &or_dummy(z);
    let s = back_substitution(de);

    let red = reduced(a, d, de, z);
    if !red.b {
        let i = subs_list(&cancel(&red.rest(a, d, de, z)), &s);
        let i = non_elementary_integral(&i, &de.x);
        return (red.elementary_part(None, &s, de, z), i, false);
    }

    // h - Dg2 + r
    let p = must_poly(&red.polynomial_part(de, z), one(de.t()));

    let (q, i, b) = integrate_primitive_polynomial(&p, de);

    let ret = red.elementary_part(Some(&q), &s, de, z);
    let mut i = cancel(&i.as_expr());
    if !b {
        // TODO: This does not do the right thing when b is False
        i = non_elementary_integral(&subs_list(&i, &s), &de.x);
    }
    (ret, i, b)
}

/// `integrate_hyperexponential_polynomial(p, DE, z)`: `(qa, qd, b)`.
pub fn integrate_hyperexponential_polynomial(
    p: &Poly,
    de: &DifferentialExtension,
    z: &Expr,
) -> (Poly, Poly, bool) {
    let t1 = de.t().clone();
    let dtt = de.d().exquo(&poly_of(&t1, &t1), true);
    let mut qa = poly_int(0, &t1);
    let mut qd = poly_int(1, &t1);
    let mut b = true;

    if p.rep.is_zero() {
        return (qa, qd, b);
    }

    let nth = |x: &Expr, i: i64| {
        let opt = Options {
            expand: Some(false),
            ..Options::with_gens(one(x))
        };
        // If you get no polynomial here then this should really not have
        // expand=False
        as_poly_with(p, &opt).unwrap_or_else(|| no_poly()).nth(&[i])
    };
    let degree = |x: &Expr| p.degree(p.level_of(x)).expect("not zero");
    de.decremented(|| {
        for i in -degree(z)..=degree(&t1) {
            if i == 0 {
                continue;
            }
            let a = if i < 0 { nth(z, -i) } else { nth(&t1, i) };

            let (aa, ad) = frac_in_field(&a, de.t());
            let (aa, ad) = aa.cancel_include(&ad);
            let idt = poly_int(i, &t1).mul(&dtt);
            let (idta, idtd) = frac_in_field(&idt, de.t());
            let found = elementary(|| {
                let t = de.t();
                let v = risch_de(&idta, &idtd, &poly_of(&aa, t), &poly_of(&ad, t), de);
                Some(frac_in_cancel(&v, &t1))
            });
            match found {
                None => b = false,
                Some((va, vd)) => {
                    let power = Poly::from_basic(&t1.powi(i), &Options::default());
                    qa = qa.mul(&vd).add(&va.mul(&power).mul(&qd));
                    qd = qd.mul(&vd);
                }
            }
        }
    });
    (qa, qd, b)
}

/// `integrate_hyperexponential(a, d, DE, z=z, conds=conds)`: `(g, i, b)`.
pub fn integrate_hyperexponential(
    a: &Poly,
    d: &Poly,
    de: &DifferentialExtension,
    z: Option<&Expr>,
    conds: &str,
) -> (Expr, Expr, bool) {
    // XXX: a and d must be canceled, or this might return incorrect results
    let z = &or_dummy(z);
    let s = back_substitution(de);

    let red = reduced(a, d, de, z);
    if !red.b {
        let i = cancel(&subs_list(&red.rest(a, d, de, z), &s));
        let i = non_elementary_integral(&i, &de.x);
        return (red.elementary_part(None, &s, de, z), i, false);
    }

    // p should be a polynomial in t and 1/t, because Sirr == k[t, 1/t]
    // h - Dg2 + r
    let t = de.t();
    let p = red.polynomial_part(de, z);
    let pp = as_poly_1t(&p, t, z);

    let (qa, qd, b) = integrate_hyperexponential_polynomial(&pp, de, z);

    let mut i = pp.nth(&[0, 0]);

    let mut ret = red.elementary_part(None, &s, de, z);

    let qas = subs_list(&qa.as_expr(), &s);
    let qds = subs_list(&qd.as_expr(), &s);
    let q = ops::div(&qas, &qds);
    if conds == "piecewise" && !qds.free_symbols().contains(&de.x) {
        // We have to be careful if the exponent is S.Zero!

        // XXX: Does qd = 0 always necessarily correspond to the exponential
        // equaling 1?
        let cond = crate::relational::unequality(&qds, &s::zero());
        let at_one = subs_list(&ops::sub(&p, &i).subs(t, &s::one()), &s);
        let at_one = integrate_1(&at_one, &de.x, &IntegrateHints::default());
        ret = ops::add(&ret, &piecewise(vec![(q, cond), (at_one, s::true_())]));
    } else {
        ret = ops::add(&ret, &q);
    }

    if !b {
        i = cancel(&ops::sub(&p, &derivative_of(&(qa, qd), de)));
        i = non_elementary_integral(&subs_list(&i, &s), &de.x);
    }
    (ret, i, b)
}

/// `integrate_hypertangent_polynomial(p, DE)`: `(q, c)`.
pub fn integrate_hypertangent_polynomial(p: &Poly, de: &DifferentialExtension) -> (Poly, Poly) {
    // XXX: Make sure that sqrt(-1) is not in k.
    let t = de.t();
    let (q, r) = polynomial_reduce(p, de);
    let square = ops::add(&t.powi(2), &s::one());
    let a = de.d().exquo(&poly_of(&square, t), true);
    let two_a = ops::mul(&Expr::integer(2), &a.as_expr());
    (q, poly_of(&ops::div(&r.nth(&[1]), &two_a), t))
}

/// `integrate_nonlinear_no_specials(a, d, DE, z=z)`: `(g, b)`.
pub fn integrate_nonlinear_no_specials(
    a: &Poly,
    d: &Poly,
    de: &DifferentialExtension,
    z: Option<&Expr>,
) -> (Expr, bool) {
    // XXX: a and d must be canceled, or this might not return correct results
    let z = &or_dummy(z);
    let s = back_substitution(de);

    let red = reduced(a, d, de, z);
    if !red.b {
        return (red.elementary_part(None, &s, de, z), false);
    }

    // Because f has no specials, this should be a polynomial in t, or else
    // there is a bug.
    let t = de.t();
    let p = must_poly(&red.polynomial_part(de, z), one(t));
    let (q1, q2) = polynomial_reduce(&p, de);
    let b = !poly_has(&q2, t);

    let g = cancel(&ops::add(&quotient(&red.g1), &q1.as_expr()));
    let ret = ops::add(&subs_list(&g, &s), &residue_reduce_to_basic(&red.g2, de, z));
    (ret, b)
}

/// The arguments of `risch_integrate` after `f` and `x` (without
/// `extension`, see [`integrate_in`]).
#[derive(Clone, Copy, Debug)]
pub struct RischOptions<'a> {
    pub build: BuildOptions,
    pub conds: &'a str,
}

impl Default for RischOptions<'_> {
    fn default() -> Self {
        RischOptions {
            build: BuildOptions {
                dummy: true,
                ..BuildOptions::default()
            },
            conds: "piecewise",
        }
    }
}

/// `risch_integrate(f, x, separate_integral=True, ...)`: the elementary part
/// and the `NonElementaryIntegral` that is left, if any. Raises
/// `NotImplementedError` where the algorithm gives up.
pub fn risch_integrate_parts(
    f: &Expr,
    x: &Expr,
    options: RischOptions<'_>,
) -> (Expr, Option<Expr>) {
    super::build::in_either_order(|| {
        let de = DifferentialExtension::new(f, x, options.build);
        integrate_in(&de, options.conds)
    })
}

/// The same with `extension=DE`.
pub fn integrate_in(de: &DifferentialExtension, conds: &str) -> (Expr, Option<Expr>) {
    let (Some(fa), Some(fd)) = (&de.fa, &de.fd) else {
        no_poly();
    };
    let (mut fa, mut fd) = (fa.clone(), fd.clone());

    let mut result = s::zero();
    for case in de.cases.iter().rev() {
        if !poly_has(&fa, de.t()) && !poly_has(&fd, de.t()) && *case != "base" {
            de.decrement_level();
            (fa, fd) = frac_in(&(fa, fd), de.t());
            continue;
        }

        (fa, fd) = fa.cancel_include(&fd);
        let (ans, i, b) = match *case {
            "exp" => integrate_hyperexponential(&fa, &fd, de, None, conds),
            "primitive" => integrate_primitive(&fa, &fd, de, None),
            "base" => {
                // XXX: We can't call ratint() directly here because it
                // doesn't handle polynomials correctly.
                let f = ops::div(&fa.as_expr(), &fd.as_expr());
                let hints = IntegrateHints {
                    risch: Some(false),
                    ..IntegrateHints::default()
                };
                (integrate_1(&f, &de.x, &hints), s::zero(), false)
            }
            _ => raise(
                ErrorKind::NotImplementedError,
                "Only exponential and logarithmic extensions are currently supported.",
            ),
        };

        result = ops::add(&result, &ans);
        if b {
            de.decrement_level();
            (fa, fd) = frac_in(&i, de.t());
            continue;
        }
        let Some(backsubs) = &de.backsubs else {
            raise(
                ErrorKind::ValueError,
                "When a single argument is passed to subs it should be a dictionary",
            );
        };
        result = subs_list(&result, backsubs);
        let i = (i.is_zero() != Some(true)).then(|| {
            if !i.is_cls(C::NonElementaryIntegral) {
                raise(
                    ErrorKind::AttributeError,
                    format!("'{}' object has no attribute 'function'", i.class_name()),
                );
            }
            let f = subs_list(i.arg(0), backsubs);
            non_elementary_integral(&f, &de.x)
        });
        return (result, i);
    }
    raise(ErrorKind::TypeError, "risch_integrate returned None")
}

/// `risch_integrate(f, x, ...)`.
pub fn risch_integrate_with(f: &Expr, x: &Expr, options: RischOptions<'_>) -> Expr {
    joined(risch_integrate_parts(f, x, options))
}

/// `result + i`.
pub fn joined((result, i): (Expr, Option<Expr>)) -> Expr {
    match i {
        Some(i) => ops::add(&result, &i),
        None => ops::add(&result, &s::zero()),
    }
}

/// `risch_integrate(f, x)` with its default options.
pub fn risch_integrate(f: &Expr, x: &Expr) -> Expr {
    risch_integrate_with(f, x, RischOptions::default())
}
