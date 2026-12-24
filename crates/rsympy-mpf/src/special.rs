//! mpmath's special functions by name, as `getattr(mpmath, name)(*args)`
//! finds them.

use crate::ctx::{self, CtxResult, Value};
use crate::pynum::{N, attempt};
use crate::{ctx_bessel as b, ctx_elliptic as l, ctx_expint as x, ctx_hyper as h};
use crate::{ctx_orthogonal as o, ctx_quad as q, ctx_zeta as z};

/// `getattr(ctx, name)(*args)`; `None` for a name this module does not
/// know. A `derivative` is the last argument. The precision and rounding
/// are the context's; they are restored when the function raises.
pub fn call(name: &str, args: &[N]) -> Option<CtxResult<Value>> {
    let one = N::from(1);
    let deriv = |i: usize| args.get(i).map_or(0, N::small);
    let f: Box<dyn Fn() -> N> = match (name, args) {
        ("log1p", [z]) => Box::new(|| q::log1p(z)),
        ("expm1", [z]) => Box::new(|| q::expm1(z)),
        ("powm1", [x, y]) => Box::new(|| q::powm1(x, y)),
        ("erf", [z]) => Box::new(|| x::erf(z)),
        ("erfc", [z]) => Box::new(|| x::erfc(z)),
        ("erfi", [z]) => Box::new(|| x::erfi(z)),
        ("erfinv", [z]) => Box::new(|| x::erfinv(z)),
        ("ei", [z]) => Box::new(|| x::ei(z)),
        ("e1", [z]) => Box::new(|| x::e1(z)),
        ("expint", [n, z]) => Box::new(|| x::expint(n, z)),
        ("li", [z]) => Box::new(|| x::li(z, false)),
        ("Li", [z]) => Box::new(|| x::li(z, true)),
        ("ci", [z]) => Box::new(|| x::ci(z)),
        ("si", [z]) => Box::new(|| x::si(z)),
        ("chi", [z]) => Box::new(|| x::chi(z)),
        ("shi", [z]) => Box::new(|| x::shi(z)),
        ("fresnels", [z]) => Box::new(|| x::fresnels(z)),
        ("fresnelc", [z]) => Box::new(|| x::fresnelc(z)),
        ("gammainc", [z, a]) => Box::new(|| x::gammainc(z, a, None, false)),
        ("gammainc", [z, a, b]) => Box::new(|| x::gammainc(z, a, Some(b), false)),
        ("gammainc_regularized", [z, a, b]) => Box::new(|| x::gammainc(z, a, Some(b), true)),
        ("betainc", [a, b, x1, x2]) => Box::new(|| x::betainc(a, b, x1, x2, false)),
        ("betainc_regularized", [a, b, x1, x2]) => Box::new(|| x::betainc(a, b, x1, x2, true)),
        ("beta", [a, b]) => Box::new(|| h::beta(a, b)),
        ("besselj", [n, z] | [n, z, _]) => Box::new(move || b::besselj(n, z, deriv(2))),
        ("bessely", [n, z] | [n, z, _]) => Box::new(move || b::bessely(n, z, deriv(2))),
        ("besseli", [n, z]) => Box::new(|| b::besseli(n, z)),
        ("besselk", [n, z]) => Box::new(|| b::besselk(n, z)),
        ("hankel1", [n, z]) => Box::new(|| b::hankel1(n, z)),
        ("hankel2", [n, z]) => Box::new(|| b::hankel2(n, z)),
        ("airyai", [z] | [z, _]) => Box::new(move || b::airyai(z, deriv(1))),
        ("airybi", [z] | [z, _]) => Box::new(move || b::airybi(z, deriv(1))),
        ("besseljzero", [v, m]) => Box::new(|| b::bessel_zero(1, v, m.small())),
        ("besselyzero", [v, m]) => Box::new(|| b::bessel_zero(2, v, m.small())),
        ("hyp0f1", [b, z]) => Box::new(move || h::hyp0f1(b, z)),
        ("hyp1f1", [a, b, z]) => Box::new(move || h::hyp1f1(a, b, z)),
        ("hyp2f1", [a, b, c, z]) => Box::new(move || h::hyp2f1(a, b, c, z)),
        ("hyperu", [a, b, z]) => Box::new(move || h::hyperu(a, b, z)),
        ("appellf1", [a, b1, b2, c, u, v]) => Box::new(|| h::appellf1(a, b1, b2, c, u, v)),
        ("bernpoly", [n, z]) => Box::new(|| z::bernpoly(n, z)),
        ("eulerpoly", [n, z]) => Box::new(|| z::eulerpoly(n, z)),
        ("bell", [n]) => Box::new(|| z::bell(n, &one)),
        ("bell", [n, x]) => Box::new(|| z::bell(n, x)),
        ("zeta", [s]) => Box::new(|| z::zeta(s, &one, 0)),
        ("zeta", [s, a] | [s, a, _]) => Box::new(move || z::zeta(s, a, deriv(2))),
        ("altzeta", [s]) => Box::new(|| z::altzeta(s)),
        ("polylog", [s, z]) => Box::new(|| z::polylog(s, z)),
        ("lerchphi", [z, s, a]) => Box::new(|| z::lerchphi(z, s, a)),
        ("stieltjes", [n]) => Box::new(|| z::stieltjes(n, &one)),
        ("stieltjes", [n, a]) => Box::new(|| z::stieltjes(n, a)),
        ("ellipk", [m]) => Box::new(|| l::ellipk(m)),
        ("ellipe", [m]) => Box::new(|| l::ellipe(m)),
        ("ellipe", [phi, m]) => Box::new(|| l::ellipe_incomplete(phi, m)),
        ("ellipf", [phi, m]) => Box::new(|| l::ellipf(phi, m)),
        ("ellippi", [n, m]) => Box::new(|| l::ellippi(n, None, m)),
        ("ellippi", [n, phi, m]) => Box::new(|| l::ellippi(n, Some(phi), m)),
        ("hermite", [n, z]) => Box::new(|| o::hermite(n, z)),
        ("gegenbauer", [n, a, z]) => Box::new(|| o::gegenbauer(n, a, z)),
        ("jacobi", [n, a, b, x]) => Box::new(|| o::jacobi(n, a, b, x)),
        ("laguerre", [n, a, z]) => Box::new(|| o::laguerre(n, a, z)),
        ("legendre", [n, x]) => Box::new(|| o::legendre(n, x)),
        ("legenp", [n, m, z]) => Box::new(|| o::legenp(n, m, z)),
        ("chebyt", [n, x]) => Box::new(|| o::chebyt(n, x)),
        ("chebyu", [n, x]) => Box::new(|| o::chebyu(n, x)),
        ("spherharm", [l, m, t, p]) => Box::new(|| o::spherharm(l, m, t, p)),
        _ => return None,
    };
    Some(run(f))
}

/// `ctx.hyper(ap, bq, z)`.
pub fn hyper(ap: &[N], bq: &[N], z: &N) -> CtxResult<Value> {
    run(|| h::hyper(ap, bq, z, &h::Kw::default()))
}

/// `ctx.meijerg([an, ap], [bm, bq], z, r)`.
pub fn meijerg(an: &[N], ap: &[N], bm: &[N], bq: &[N], z: &N, r: &N) -> CtxResult<Value> {
    run(|| h::meijerg(an, ap, bm, bq, z, r))
}

fn run(f: impl FnOnce() -> N) -> CtxResult<Value> {
    ctx::workprec(ctx::prec(), || attempt(|| f().value()))
}
