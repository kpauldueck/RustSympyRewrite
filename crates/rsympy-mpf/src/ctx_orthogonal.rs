//! `mpmath/functions/orthogonal.py`: the orthogonal polynomials as
//! functions of a general degree.

// Python idioms the ports keep: `0 * x` makes a zero of the type of `x`,
// and nan makes `a < b` and `b >= a` differ.
#![allow(clippy::erasing_op, clippy::cloned_ref_to_slice_refs)]
#![allow(clippy::manual_range_contains, clippy::neg_cmp_op_on_partial_ord)]

use crate::ctx::{prec, set_prec};
use crate::ctx_hyper::{Kw, Term, hyp2f1, hypercomb};
use crate::pynum::*;
use crate::{ns, term};

/// `_hermite_param(ctx, n, z, 0)`.
fn hermite_param(n: &N, z: &N) -> Vec<Term> {
    let (n, _) = convert_param(n);
    let z = z.conv();
    let q = N::from((-1, 2));
    // For re(z) > 0, 2F0 -- http://functions.wolfram.com/
    // HypergeometricFunctions/HermiteHGeneral/06/02/0009/
    if !z.truthy() {
        return vec![term!([2, pi()], [&n, 0.5], [], [&q * (&n - 1)], [], [], 0)];
    }
    let can_use_2f0 = isnpint(&-&n) || z.re() > 0 || (z.re() == 0 && z.im() > 0);
    let expprec = prec() * 4 + 20;
    let w = z;
    let w2 = fmul(&w, &w, expprec);
    let rw2 = fdiv(&N::from(1), &w2, expprec);
    let nrw2 = fneg(&rw2, EXACT);
    let nw = fneg(&w, EXACT);
    if can_use_2f0 {
        return vec![term!(
            [2, &w],
            [&n, &n],
            [],
            [],
            [&q * &n, &q * (&n - 1)],
            [],
            nrw2
        )];
    }
    vec![
        term!(
            [2, &nw],
            [&n, &n],
            [],
            [],
            [&q * &n, &q * (&n - 1)],
            [],
            nrw2
        ),
        term!(
            [2, pi(), &nw],
            [&n + 2, 0.5, 1],
            [],
            [&q * &n],
            [&q * (&n - 1)],
            [1 - &q],
            w2
        ),
    ]
}

/// `ctx.hermite(n, z)`.
pub fn hermite(n: &N, z: &N) -> N {
    hypercomb(&|_| hermite_param(n, z), &[], &Kw::default())
}

/// `ctx.gegenbauer(n, a, z)`.
pub fn gegenbauer(n: &N, a: &N, z: &N) -> N {
    let (n, a, z) = (&n.conv(), &a.conv(), &z.conv());
    wrapped(|| {
        // Special cases: a+0.5, a*2 poles
        if isnpint(a) {
            return 0 * (z + n);
        }
        let h = |n: &N, a: &N| {
            let a2 = 2 * a;
            vec![term!(
                [],
                [],
                [n + &a2],
                [n + 1, &a2],
                [-n, n + &a2],
                [a + 0.5],
                0.5 * (1 - z)
            )]
        };
        if isnpint(&(a + 0.5)) {
            // TODO: something else is required here
            if isnpint(&(n + 1)) {
                not_implemented();
            }
            return hypercomb(&|p| h(n, &p[0]), &[a.clone()], &Kw::default());
        }
        hypercomb(&|p| h(&p[0], a), &[n.clone()], &Kw::default())
    })
}

/// `ctx.jacobi(n, a, b, x)`.
pub fn jacobi(n: &N, a: &N, b: &N, x: &N) -> N {
    let (n, a, b, x) = (&n.conv(), &a.conv(), &b.conv(), &x.conv());
    wrapped(|| {
        if !isnpint(a) {
            let h = |p: &[N]| {
                let n = &p[0];
                vec![term!(
                    [],
                    [],
                    [a + n + 1],
                    [n + 1, a + 1],
                    [-n, a + b + n + 1],
                    [a + 1],
                    (1 - x) * 0.5
                )]
            };
            return hypercomb(&h, &[n.clone()], &Kw::default());
        }
        if !isint(b) {
            let h = |p: &[N]| {
                let (n, a) = (&p[0], &p[1]);
                vec![term!(
                    [],
                    [],
                    [-b],
                    [n + 1, -b - n],
                    [-n, a + b + n + 1],
                    [b + 1],
                    (x + 1) * 0.5
                )]
            };
            return hypercomb(&h, &[n.clone(), a.clone()], &Kw::default());
        }
        // XXX: determine appropriate limit
        let c = ok(crate::ctx_gamma::binomial(&(n + a).value(), &n.value()));
        N::V(c) * hyp2f1(-n, 1 + n + a + b, a + 1, &((1 - x) / 2))
    })
}

/// `ctx.laguerre(n, a, z)`.
pub fn laguerre(n: &N, a: &N, z: &N) -> N {
    // XXX: limits, poles
    let (n, a, z) = (&n.conv(), &a.conv(), &z.conv());
    wrapped(|| {
        let h = |p: &[N]| {
            let a = &p[0];
            vec![term!([], [], [a + n + 1], [a + 1, n + 1], [-n], [a + 1], z)]
        };
        hypercomb(&h, &[a.clone()], &Kw::default())
    })
}

/// `ctx.legendre(n, x)`.
pub fn legendre(n: &N, x: &N) -> N {
    let (n, x) = (n.conv(), &x.conv());
    wrapped(|| {
        let mut n = n.clone();
        if isint(&n) {
            let k = n.small();
            n = N::from(k);
            // Accuracy near zeros
            if (k + i64::from(k < 0)) & 1 == 1 {
                if !x.truthy() {
                    return x.clone();
                }
                let mag = mag(x);
                if mag < -2 * prec() - 10 {
                    return x.clone();
                }
                if mag < -5 {
                    set_prec(prec() - mag.small());
                }
            }
        }
        hyp2f1(-&n, &n + 1, 1, &((1 - x) / 2))
    })
}

/// `ctx.legenp(n, m, z)` (`type=2`).
pub fn legenp(n: &N, m: &N, z: &N) -> N {
    let (n, m, z) = (n.conv(), m.conv(), &z.conv());
    if !m.truthy() {
        return legendre(&n, z);
    }
    let h = |p: &[N]| {
        let (n, m) = (&p[0], &p[1]);
        let g = m * 0.5;
        vec![term!(
            [1 + z, 1 - z],
            [&g, -&g],
            [],
            [1 - m],
            [-n, n + 1],
            [1 - m],
            0.5 * (1 - z)
        )]
    };
    hypercomb(&h, &[n, m], &Kw::default())
}

/// `not x and ctx.isint(n) and int(ctx._re(n)) % 2 == 1`.
fn odd_at_zero(n: &N, x: &N) -> bool {
    !x.truthy() && isint(n) && n.re().small().rem_euclid(2) == 1
}

/// `ctx.chebyt(n, x)`.
pub fn chebyt(n: &N, x: &N) -> N {
    let (n, x) = (&n.conv(), &x.conv());
    wrapped(|| {
        if odd_at_zero(n, x) {
            return x * 0;
        }
        hyp2f1(-n, n, (1, 2), &((1 - x) / 2))
    })
}

/// `ctx.chebyu(n, x)`.
pub fn chebyu(n: &N, x: &N) -> N {
    let (n, x) = (&n.conv(), &x.conv());
    wrapped(|| {
        if odd_at_zero(n, x) {
            return x * 0;
        }
        (n + 1) * hyp2f1(-n, n + 2, (3, 2), &((1 - x) / 2))
    })
}

/// `ctx.spherharm(l, m, theta, phi)`.
pub fn spherharm(l: &N, m: &N, theta: &N, phi: &N) -> N {
    let (l, m, theta, phi) = (l.conv(), m.conv(), &theta.conv(), &phi.conv());
    let l_isint = isint(&l);
    let m_isint = isint(&m);
    let zero_j = || zero() * N::C(0.0, 1.0);
    if l_isint && l < 0 && m_isint {
        return spherharm(&-(l + 1), &m, theta, phi);
    }
    if *theta == 0 && m_isint && m < 0 {
        return zero_j();
    }
    let natural = l_isint && l >= 0 && m_isint;
    if natural && m.abs() > l {
        return zero_j();
    }
    let h = |p: &[N]| {
        let (l, m) = (&p[0], &p[1]);
        if natural {
            let absm = &m.abs();
            let c = (2 * l + 1) * fac(&(l + absm)) / pi() / fac(&(l - absm));
            return vec![term!(
                [-1, expj(&(m * phi)), c, sin(theta).pow(2), fac(absm), 2],
                [0.5 * m * (sign(m) + 1), 1, 0.5, 0.5 * absm, -1, -absm - 1],
                [],
                [],
                [absm - l, l + absm + 1],
                [absm + 1],
                sin(&(0.5 * theta)).pow(2)
            )];
        }
        if isnpint(&(l - m + 1)) || isnpint(&(l + m + 1)) || isnpint(&(1 - m)) {
            return vec![term!([0], [-1], [], [], [], [], 0)];
        }
        let (cos, sin) = cos_sin(&(0.5 * theta));
        vec![term!(
            [
                0.5 * expj(&(m * phi)),
                (2 * l + 1) / pi(),
                gamma(&(l - m + 1)),
                gamma(&(l + m + 1)),
                cos.pow(2),
                sin.pow(2)
            ],
            [1, 0.5, 0.5, -0.5, 0.5 * m, -0.5 * m],
            [],
            [1 - m],
            [-l, l + 1],
            [1 - m],
            sin.pow(2)
        )]
    };
    hypercomb(&h, &[l, m], &Kw::default())
}
