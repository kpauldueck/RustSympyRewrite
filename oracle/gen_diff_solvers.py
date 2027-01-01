"""Generate SciPy's own numbers for the solvers of `crates/rsympy-scipy`.

    python oracle/gen_diff_solvers.py

Writes crates/rsympy-scipy/tests/solvers.txt: a line for each problem, with its
name and the numbers that its solver gives, the steps and evaluations too.
`tests/solvers.rs` has the same problems by the same names.

Run with a Python that has scipy, or nothing is written.
"""

import math
import os
import pathlib
import sys

os.environ["NPY_DISABLE_CPU_FEATURES"] = "X86_V3 X86_V4 AVX512_ICL AVX512_SPR"

try:
    import numpy as np
    from scipy.integrate import odeint
    from scipy.optimize import bisect, brenth, brentq, leastsq, minimize, ridder
    from scipy.optimize._minpack_py import _root_hybr
except ImportError:
    print("scipy is not here: the numbers stay as they are")
    sys.exit(0)

OUT = pathlib.Path(__file__).parents[1] / "crates/rsympy-scipy/tests/solvers.txt"
LINES = []


def show(name, *values):
    LINES.append(" ".join([name, *(repr(float(x)) for v in values for x in np.ravel(v))]))


def rosen(x):
    return [10 * (x[1] - x[0] ** 2), 1 - x[0]]


def jrosen(x):
    return np.array([[-20 * x[0], 10], [-1, 0]])


def powell(x):
    return [x[0] + 10 * x[1], 5**0.5 * (x[2] - x[3]), (x[1] - 2 * x[2]) ** 2, 10**0.5 * (x[0] - x[3]) ** 2]


def trid(x):
    n = len(x)
    r = (3 - 2 * x) * x + 1
    r[1:] -= x[:-1]
    r[:-1] -= 2 * x[1:]
    return r


for name, f, x, kw in [
    ("rosen", rosen, [-1.2, 1], {}),
    ("jrosen", rosen, [-1.2, 1], dict(jac=jrosen)),
    ("trid", trid, [-1.0] * 9, {}),
    ("band", trid, [-1.0] * 9, dict(band=(1, 1))),
]:
    s = _root_hybr(f, x, **kw)
    show(name, s.x, s.fun, [s.status, s.nfev], s.qtf, s.r)
y = np.array([0.14, 0.18, 0.22, 0.25, 0.29, 0.32, 0.35, 0.39, 0.37, 0.58, 0.73, 0.96, 1.34, 2.1, 4.39])


def bard(x):
    u = np.arange(1, 16.0)
    v = 16 - u
    w = np.minimum(u, v)
    return y - (x[0] + u / (v * x[1] + w * x[2]))


def exp(p):
    t = np.linspace(0, 4, 20)
    return p[0] * np.exp(-p[1] * t) + p[2] - (2.5 * np.exp(-1.3 * t) + 0.5 + 0.01 * np.sin(37 * t))


def jexp(p):
    t = np.linspace(0, 4, 20)
    e = np.exp(-p[1] * t)
    return np.array([e, -p[0] * t * e, 0 * t + 1]).T


for name, f, x, kw in [
    ("bard", bard, [1, 1, 1.0], {}),
    ("exp", exp, [1, 1, 1.0], {}),
    ("jexp", exp, [1, 1, 1.0], dict(Dfun=jexp)),
]:
    s = leastsq(f, x, full_output=True, **kw)
    show(name, s[0], [s[4], s[2]["nfev"]], s[2]["qtf"], s[2]["ipvt"], np.diag(s[2]["fjac"][:3, :3]))


def rob(y, t):
    return [
        -0.04 * y[0] + 10000.0 * y[1] * y[2],
        0.04 * y[0] - 10000.0 * y[1] * y[2] - 30000000.0 * y[1] ** 2,
        30000000.0 * y[1] ** 2,
    ]


def vdp(y, t):
    return [y[1], 1000 * (1 - y[0] ** 2) * y[1] - y[0]]


def pend(y, t):
    return [y[1], -0.25 * y[1] - 5 * np.sin(y[0])]


def jrob(y, t):
    return [
        [-0.04, 10000.0 * y[2], 10000.0 * y[1]],
        [0.04, -10000.0 * y[2] - 60000000.0 * y[1], -10000.0 * y[1]],
        [0, 60000000.0 * y[1], 0],
    ]


for name, f, y0, t, kw in [
    ("pend", pend, [3.0415926535, 0], np.linspace(0, 10, 11), {}),
    ("rob", rob, [1, 0, 0], [0, 0.4, 4, 40, 400, 4000], dict(rtol=0.0001, atol=[1e-06, 1e-10, 1e-06])),
    ("jrob", rob, [1, 0, 0], [0, 0.4, 4, 40, 400, 4000], dict(rtol=0.0001, atol=[1e-06, 1e-10, 1e-06], Dfun=jrob)),
    ("vdp", vdp, [2, 0], np.linspace(0, 3000, 7), {"mxstep": 5000}),
    ("crit", pend, [1, 0], [0, 1, 2, 3], dict(tcrit=[1.5])),
]:
    r, i = odeint(f, y0, t, full_output=True, **kw)
    show(name, r[1:], i["hu"], i["tcur"], i["nst"], i["nfe"], i["nje"], i["nqu"], i["mused"], i["tsw"])


def rosn(x):
    return sum(100 * (x[1:] - x[:-1] ** 2) ** 2 + (1 - x[:-1]) ** 2)


def rosng(x):
    g = np.zeros_like(x)
    a = x[1:] - x[:-1] ** 2
    g[:-1] = -400 * x[:-1] * a - 2 * (1 - x[:-1])
    g[1:] += 200 * a
    return g


for name, x, b, o in [
    ("free", [-1.2, 1, -1.2, 1, 0.5], None, {}),
    ("bound", [-1.2, 1, -1.2, 1, 0.5], [(-2, 0.8), (0.3, None), (None, 0.7), (-1, 2), (None, None)], {}),
    ("small", [3.0] * 8, [(1.5, 5)] * 8, {}),
    ("mem", [-1.2, 1] * 10, None, dict(maxcor=3, maxiter=30)),
    (
        "tight",
        [-1.2, 1] * 10,
        [(-1.5, 0.9 + 0.02 * i) for i in range(20)],
        dict(maxcor=4, gtol=1e-09, ftol=1e-15, maxiter=30),
    ),
]:
    s = minimize(rosn, x, jac=rosng, method="L-BFGS-B", bounds=b, options=o)
    show(name, s.x, [s.fun, s.nfev, s.nit], s.jac)
for m in (bisect, ridder, brentq, brenth):
    for i, (f, a, b) in enumerate(
        [
            (lambda x: x**3 - 2 * x - 5, 2, 3),
            (lambda x: math.cos(x) - x, 0, 1),
            (lambda x: math.exp(-x) - 0.001 * x, -1, 20),
        ]
    ):
        r = m(f, a, b, full_output=True)[1]
        show(m.__name__ + str(i), [r.root, r.function_calls, r.iterations])


def slsqp(name, f, g, x, b, cons, **o):
    s = minimize(f, x, jac=g, method="SLSQP", bounds=b, constraints=cons, options=o)
    show(name, s.x, [s.fun, s.status, s.nit, s.nfev, s.njev], s.multipliers)


q = lambda x: (x[0] - 1) ** 2 + (x[1] - 2.5) ** 2
dq = lambda x: np.array([2 * (x[0] - 1), 2 * (x[1] - 2.5)])
slsqp(
    "quad",
    q,
    dq,
    [2.0, 0],
    [(0, None), (0, None)],
    [
        dict(type="ineq", fun=lambda x: x[0] - 2 * x[1] + 2),
        dict(type="ineq", fun=lambda x: -x[0] - 2 * x[1] + 6),
        dict(type="ineq", fun=lambda x: -x[0] + 2 * x[1] + 2),
    ],
)
h = lambda x: x[0] * x[3] * (x[0] + x[1] + x[2]) + x[2]
dh = lambda x: np.array([x[3] * (2 * x[0] + x[1] + x[2]), x[0] * x[3], x[0] * x[3] + 1, x[0] * (x[0] + x[1] + x[2])])
slsqp(
    "hs71",
    h,
    dh,
    [1.0, 5, 5, 1],
    [(1, 5)] * 4,
    [
        dict(type="eq", fun=lambda x: sum(x * x) - 40, jac=lambda x: 2 * x),
        dict(
            type="ineq",
            fun=lambda x: x[0] * x[1] * x[2] * x[3] - 25,
            jac=lambda x: np.array([x[1] * x[2] * x[3], x[0] * x[2] * x[3], x[0] * x[1] * x[3], x[0] * x[1] * x[2]]),
        ),
    ],
)
slsqp("ros", rosn, rosng, [-1.2, 1, -1.2, 1.0, 0.5], None, [])
slsqp(
    "circle",
    rosn,
    rosng,
    [0.1, 0.1],
    None,
    [dict(type="ineq", fun=lambda x: 1 - x[0] ** 2 - x[1] ** 2, jac=lambda x: -2 * x)],
)
slsqp(
    "none",
    q,
    dq,
    [2.0, 0],
    None,
    [
        dict(type="eq", fun=lambda x: x[0] + x[1] - 1, jac=lambda x: np.array([1.0, 1])),
        dict(type="eq", fun=lambda x: x[0] + x[1] - 2, jac=lambda x: np.array([1.0, 1])),
    ],
)

OUT.write_text("\n".join(LINES) + "\n")
