"""Differential vectors for `sympy.integrals.rde` and `sympy.integrals.prde`.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_rde.py

Writes oracle/diff/core_rde.json, replayed by
crates/rsympy-core/tests/diff_rde.rs. Every function on random polynomials
over towers of base, primitive, exponential and hypertangent monomials; the
equations are in part made from a solution, so that there is one.

The first argument of most vectors is the extension: `(D, level)` or
`(D, level, T, exts, extargs)`. A `PolyMatrix` is written as `(rows, cols,
the zero of its ring, items)`.
"""

import random
import sys
from pathlib import Path

from sympy import I, Poly, Rational, S, cancel, exp, sqrt, symbols
from sympy.integrals import prde, rde
from sympy.integrals.risch import DifferentialExtension, derivation, frac_in
from sympy.polys.polymatrix import PolyMatrix
from sympy.polys.rings import PolyElement

import exprenc
from exprenc import vector, write

sys.path.insert(0, str(Path(__file__).parent / "suite"))
import codec  # noqa: E402

POLYS = {}
_structured = codec._structured


def _sorted(v, p):
    """The terms of a `PolyElement` in one order for every hash seed."""
    if isinstance(v, PolyElement):
        terms = [f"({tuple(m)!r}, {codec._elem_text(c, p)})" for m, c in sorted(dict.items(v), key=lambda i: i[0])]
        return f"PolyElement_({codec._ring_text(v.ring, p)}, {codec._tuple(terms)})"
    return _structured(v, p)


codec._structured = _sorted
_enc, _dec = exprenc.enc, exprenc.dec


def enc(e):
    """`exprenc.enc`, and a Poly in the spelling of oracle/suite/codec.py."""
    if not isinstance(e, Poly):
        return _enc(e)
    text = codec._Text().doprint(e)
    POLYS[text] = e
    return text


exprenc.enc = enc
exprenc.dec = lambda text: POLYS[text] if text.startswith("Poly(") else _dec(text)

x, t0, t1, t, z = symbols("x t0 t1 t z")
R = Rational
ONE = Poly(1, x)

# (D, coefficients below the last monomial)
TOWERS = {
    "base": ([ONE], [S(1), S(2), S(-3), R(1, 2), S(-1)]),
    "exp": ([ONE, Poly(t, t)], [S(1), S(2), S(-1), x, x + 1, 1/x, R(1, 2)]),
    "prim": ([ONE, Poly(1/x, t)], [S(1), S(-2), x, x**2, 1/x, x - 1]),
    "tan": ([ONE, Poly(t**2 + 1, t)], [S(1), S(2), x, S(-1)]),
    "exp2": ([ONE, Poly(2*x*t, t)], [S(1), x, S(-2), 1/(x + 1)]),
    "primexp": ([ONE, Poly(1/x, t0), Poly(t/x, t)], [S(1), x, t0, S(-1)]),
    "expprim": ([ONE, Poly(t0, t0), Poly(t0/(t0 + 1), t)], [S(1), t0, x, S(2)]),
    "other": ([ONE, Poly(t**3 + 1, t)], [S(1), S(2), x]),
}

# (D, T, exts, extargs) for the structure theorems
STRUCTURES = [
    ([ONE, Poly(1/x, t0)], [None, "log"], [None, x]),
    ([ONE, Poly(t0, t0)], [None, "exp"], [None, x]),
    ([ONE, Poly(2*x*t0, t0)], [None, "exp"], [None, x**2]),
    ([ONE, Poly(1/x, t0), Poly(1/(x + 1), t1)], [None, "log", "log"], [None, x, x + 1]),
    ([ONE, Poly(1/x, t0), Poly(t1, t1)], [None, "log", "exp"], [None, x, x]),
    ([ONE, Poly(t0, t0), Poly(1/(x + 1), t1)], [None, "exp", "log"], [None, x, x + 1]),
    ([ONE, Poly(t0/2, t0)], [None, "exp"], [None, x/2]),
]


def extension(de):
    if len(de) == 2:
        out = DifferentialExtension(extension={"D": list(de[0])})
    else:
        d, _, ts, exts, args = de
        out = DifferentialExtension(extension={
            "D": list(d), "T": list(ts), "x": x, "exts": list(exts), "extargs": list(args)})
    for _ in range(-1 - de[1]):
        out.decrement_level()
    return out


def plain(v):
    """The value with its matrices taken apart."""
    if isinstance(v, PolyMatrix):
        items = [v[i, j] for i in range(v.rows) for j in range(v.cols)]
        return (v.rows, v.cols, Poly(0, *v.gens, domain=v.domain), items)
    if isinstance(v, (tuple, list)):
        return type(v)(map(plain, v))
    return v


def random_poly(rng, name, degree):
    d, coeffs = TOWERS[name]
    var = d[-1].gen
    return Poly([rng.choice([S.Zero, *coeffs]) for _ in range(degree)] + [rng.choice(coeffs)], var)


def nonzero(rng, name, degree):
    while True:
        p = random_poly(rng, name, degree)
        if not p.is_zero:
            return p


def fraction(rng, name, n=2, d=1):
    a = random_poly(rng, name, rng.randint(0, n))
    b = nonzero(rng, name, rng.randint(0, d))
    return a.cancel(b, include=True)


def as_fraction(e, var):
    return frac_in(cancel(e), var, field=True)


def quotient(f):
    return f[0].as_expr()/f[1].as_expr()


def main():
    rng = random.Random(3)
    vectors = []

    def add(name, args, fn=None):
        if fn is None:
            f = getattr(rde, name, None) or getattr(prde, name)

            def fn(de, *a):
                return plain(f(*a, extension(de)))
        vectors.append(vector(name, args, fn))

    for name in ("base", "exp", "prim", "tan", "exp2"):
        for _ in range(3):
            a, d, p = (nonzero(rng, name, rng.randint(0, 3)) for _ in range(3))
            var = p.gen
            if p.degree() > 0:
                add("order_at", [a*p**rng.randint(0, 3), p, var], rde.order_at)
            add("order_at_oo", [a, d, var], rde.order_at_oo)
            add("real_imag", [a, d, var], prde.real_imag)

    for name, (d, _) in TOWERS.items():
        de = (d, -1)
        var = d[-1].gen
        ext = extension(de)
        D = lambda e: derivation(e, ext, basic=True)  # noqa: E731, B023

        for _ in range(2):
            fa, fd = fraction(rng, name, 2, 2)
            add("weak_normalizer", [de, fa, fd],
                lambda de, a, d: rde.weak_normalizer(a, d, extension(de), z))
            y = quotient(fraction(rng, name, 1, 1))
            f = quotient(fraction(rng, name, 1, 1))
            for g in (D(y) + f*y, quotient(fraction(rng, name))):
                args = [de, *as_fraction(f, var), *as_fraction(g, var)]
                add("normal_denom", args)
                if name != "other":
                    add("rischDE", args)

            a = nonzero(rng, name, rng.randint(0, 2))
            b = random_poly(rng, name, rng.randint(0, 2))
            q = random_poly(rng, name, rng.randint(0, 2))
            c = a*derivation(q, ext) + b*q
            one = Poly(1, var)
            add("special_denom", [de, a, b, one, c, one])
            if name in ("exp", "tan", "exp2", "primexp"):
                p = Poly(var if name != "tan" else var**2 + 1, var)
                add("special_denom", [de, a, b, p, c, p])
                add("prde_special_denom", [de, a, b, p, [(c, p), (b, one)]])
            if not c.is_zero:
                add("bound_degree", [de, a, b, c])
            for n in (S(3), S(0), S(5)):
                add("spde", [de, a, b, c, int(n)])
            add("prde_spde", [de, a, b, [c, q], 4])
            c = derivation(q, ext) + b*q
            for n in (1, 3):
                add("solve_poly_rde", [de, b, c, n])
            add("solve_poly_rde", [de, b, random_poly(rng, name, 2), 3])

            g = [fraction(rng, name, 1, 1) for _ in range(rng.randint(1, 2))]
            add("prde_normal_denom", [de, fa, fd, g])
            add("prde_linear_constraints", [de, a, b, g])
            ps = [random_poly(rng, name, rng.randint(0, 3)) for _ in range(3)]
            if a.degree() > 0:
                add("poly_linear_constraints", [ps, a],
                    lambda ps, a: plain(prde.poly_linear_constraints(ps, a)))
            qs = [c, random_poly(rng, name, 1), Poly(1, var)][:rng.randint(1, 3)]
            if b.degree() > 0:
                add("prde_no_cancel_b_large", [de, b, qs, 2])
            else:
                add("prde_no_cancel_b_small", [de, b, qs, 2])
            if name in ("exp", "prim", "exp2"):
                b0 = Poly(rng.choice([S(1), S(-1), S(0), x]), var)
                add("prde_cancel_liouvillian", [de, b0, qs, 1])
            if name not in ("tan", "other"):
                add("param_poly_rischDE", [de, a, b, [a*derivation(q, ext) + b*q, qs[0]], 2])
                add("param_rischDE", [de, *as_fraction(f, var),
                                      [as_fraction(D(y) + f*y, var), g[0]]])
                w = as_fraction(D(quotient(fraction(rng, name, 1, 0))), var)
                add("limited_integrate_reduce", [de, *w, g])
                h = as_fraction(D(y) + 2*quotient(g[0]), var)
                add("limited_integrate", [de, *h, [g[0]]])
            u = nonzero(rng, name, 1).as_expr()*x**rng.randint(-1, 1)
            n = rng.randint(1, 3)
            h = as_fraction(D(u)/u/n, var)
            add("is_log_deriv_k_t_radical_in_field", [de, *h],
                lambda de, a, d: prde.is_log_deriv_k_t_radical_in_field(a, d, extension(de), z=z))
            add("is_log_deriv_k_t_radical_in_field", [de, *as_fraction(f, var)],
                lambda de, a, d: prde.is_log_deriv_k_t_radical_in_field(a, d, extension(de), z=z))
            if len(d) > 1:
                w = as_fraction(d[-1].as_expr()/(var if name[:3] != "tan" else 1), var)
                f1 = cancel(D(u)/u + rng.randint(1, 2)*quotient(w))
                add("parametric_log_deriv", [de, *as_fraction(f1, var), *w])
                add("parametric_log_deriv", [de, *as_fraction(f, var), *w])
                if name in ("exp", "exp2", "primexp"):
                    # as the exponential case calls it: all in the field below
                    below = d[-2].gen
                    w = cancel(d[-1].as_expr()/var)
                    v = rng.choice([x, x + 1, x**2, below, below*x, S.One])
                    f1 = cancel(D(v)/v/rng.randint(1, 2) + rng.choice([1, 2, -1, R(1, 2)])*w)
                    add("parametric_log_deriv", [(d, -2), *as_fraction(f1, below), *as_fraction(w, below)])

    for d, exts, args in STRUCTURES:
        ts = [i.gen for i in d]
        de = (d, -1, ts, exts, args)
        var = ts[-1]
        for f in (x, x**2, sqrt(2)*x, x + 1, (x + 1)**2/x, 3*x**2 + 3*x, var, 2*var + x, var**2,
                  x*var, x/2, 5*x, exp(1)*x, 1/x):
            fa, fd = as_fraction(f, var)
            add("is_deriv_k", [de, fa, fd])
            for df in (True, False):
                add("is_log_deriv_k_t_radical", [de, fa, fd, df],
                    lambda de, a, d, df: prde.is_log_deriv_k_t_radical(a, d, extension(de), Df=df))

    # constant_system on the matrices of the constraints
    for name in ("exp", "prim", "tan"):
        d, coeffs = TOWERS[name]
        for _ in range(8):
            rows, cols = rng.randint(1, 3), rng.randint(1, 3)
            items = [rng.choice([S.Zero, S.One, *coeffs]) for _ in range(rows*cols)]
            u = [rng.choice([S.Zero, S.One, x]) for _ in range(rows)]
            add("constant_system", [(d, -1), rows, cols, items, u],
                lambda de, r, c, a, u: plain(prde.constant_system(
                    PolyMatrix(r, c, a, t), PolyMatrix(r, 1, u, t), extension(de))))
    for _ in range(24):
        rows, cols = rng.randint(0, 3), rng.randint(1, 4)
        items = [rng.choice([0, 0, 1, -1, 2, R(1, 2), I]) for _ in range(rows*cols)]
        items = [S(i) for i in items]
        for name in ("nullspace", "rref", "rank"):
            add(name, [rows, cols, items, x],
                lambda r, c, i, g: plain(getattr(PolyMatrix(r, c, i, g), name)()))  # noqa: B023
    write("rde", vectors, __doc__.split("\n\n")[0])


if __name__ == "__main__":
    main()
