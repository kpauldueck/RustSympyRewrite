"""Large problems of scientific work, on both sides: time, memory and answer.

    python oracle/bench/large.py [--only REGEX] [--limit SECONDS] [--ours] [--out FILE]

Each problem is a short script in a process of its own; the last statement is
timed and its text compared. Memory is the most that only the process has
(RssAnon, looked at every 5 ms), with the preparation. `--ours` leaves SymPy
out. Build rsympy's side first, on an idle machine:
`cargo build --release -p rsympy --example ask`.
"""

import argparse
import contextlib
import json
import math
import os
import pathlib
import re
import subprocess
import sys
import threading
import time

HERE = pathlib.Path(__file__).resolve().parent
ASK = os.environ.get("ASK", str(HERE.parent.parent / "target/release/examples/ask"))

LAGRANGE = """t = symbols('t'); m, l, g = symbols('m l g', positive=True)
n = {n}; q = [Function('q%d' % i)(t) for i in range(n)]
xs = [sum(l*sin(q[j]) for j in range(i + 1)) for i in range(n)]; ys = [-sum(l*cos(q[j]) for j in range(i + 1)) for i in range(n)]
L = sum(m*(diff(xs[i], t)**2 + diff(ys[i], t)**2)/2 - m*g*ys[i] for i in range(n))"""
ROTATE = """a = symbols('a0:{n}')
def step(q, i):
    return Matrix([[cos(q), -sin(q)*cos(i), sin(q)*sin(i), cos(q)], [sin(q), cos(q)*cos(i), -cos(q)*sin(i), sin(q)], [0, sin(i), cos(i), i], [0, 0, 0, 1]])
T = eye(4)
for i in range({n}):
    T = T*step(a[i], Rational(i + 1, 3))"""

# name: (preparation, what is timed)
PROBLEMS = {
    "matrix of 40 x 40 symbols, squared": ("A = Matrix(40, 40, lambda i, j: Symbol('a%d_%d' % (i, j)))", "A*A"),
    "det of 6 x 6 symbols": ("A = Matrix(6, 6, lambda i, j: Symbol('a%d_%d' % (i, j)))", "A.det()"),
    "inverse of 4 x 4 symbols": ("A = Matrix(4, 4, lambda i, j: Symbol('a%d_%d' % (i, j)))", "A.inv()"),
    "LUsolve of 5 x 5 symbols": ("A = Matrix(5, 5, lambda i, j: Symbol('a%d_%d' % (i, j))); b = Matrix(symbols('b0:5'))", "A.LUsolve(b)"),
    "inverse of 60 x 60 rationals": ("A = Matrix(60, 60, lambda i, j: Rational((i*7 + j*j*3 + 1) % 23, i + 1) + int(i == j))", "A.inv()"),
    "det of 80 x 80 integers": ("A = Matrix(80, 80, lambda i, j: (i*i + 3*j*i + j*j*j) % 101 - 50)", "A.det()"),
    "nullspace of 40 x 60": ("A = Matrix(40, 60, lambda i, j: (i*i + 3*j*i + j*j*j) % 11 - 5)", "A.nullspace()"),
    "sparse 300 x 300, solve": ("A = SparseMatrix(300, 300, {(i, j): (4 if i == j else -1) for i in range(300) for j in (i - 1, i, i + 1) if 0 <= j < 300}); b = ones(300, 1)", "A.LDLsolve(b)"),
    "exp of a 4 x 4 matrix": ("A = Matrix([[1, 1, 0, 0], [0, 1, 1, 0], [0, 0, 2, 1], [0, 0, 0, 3]])", "(A*t).exp()"),
    "Jacobian of 12 functions": ("v = symbols('v0:12'); F = Matrix([sum(sin(v[i]*v[j])*exp(v[j]) for j in range(12)) for i in range(12)])", "F.jacobian(v)"),
    "Hessian": ("v = symbols('v0:10'); f = exp(sum(a*b for a, b in zip(v, v[1:])))*sqrt(1 + sum(a**2 for a in v))", "hessian(f, v)"),
    "Euler and Lagrange, 4 pendulums": (LAGRANGE.format(n=4), "[expand(diff(diff(L, diff(c, t)), t) - diff(L, c)) for c in q]"),
    "robot arm of 6 joints": (ROTATE.format(n=6), "T.applyfunc(expand)"),
    "robot arm, Jacobian": (ROTATE.format(n=6), "T[:3, 3].jacobian(a)"),
    "robot arm, trigsimp": (ROTATE.format(n=3), "T.applyfunc(trigsimp)"),
    "cse of a robot arm": (ROTATE.format(n=6) + "\nJ = T[:3, 3].jacobian(a)", "cse(J)"),
    "C code of a robot arm": (ROTATE.format(n=5) + "\nJ = T[:3, 3].jacobian(a)", "[ccode(e) for e in J]"),
    "Fortran and Python code": ("e = expand((x + sin(y) + z**2)**14)", "(fcode(e), pycode(e))"),
    "lambdify a long sum": ("e = expand((x + y + z)**25)", "lambdify((x, y, z), e)(0.5, 1.5, 2)"),
    "LaTeX of 5,000 terms": ("e = expand((x + y + z + 1)**28)", "latex(e)"),
    "text of 5,000 terms": ("e = expand((x + y + z + 1)**28)", "str(e)"),
    "reading 5,000 terms": ("s = str(expand((x + y + z + 1)**28))", "sympify(s)"),
    "expand to 12,000 terms": ("", "expand((x + y + z + t + 1)**20)"),
    "product of sums": ("a = expand((x + y + z)**20); b = expand((x - y + 2*z)**20)", "expand(a*b)"),
    "polys product, 5,000 terms": ("p = Poly((x + y + z + 1)**20, x, y, z); q = p + 1", "(p*q).coeffs()[:20]"),
    "sum of 20,000 terms": ("v = symbols('v0:20000')", "Add(*[a*(i % 7 - 3) for i, a in enumerate(v)])"),
    "subs in a long sum": ("v = symbols('v0:400'); e = sum(a*b for a, b in zip(v, v[1:]))", "e.subs({a: i*x for i, a in enumerate(v)})"),
    "one after the other subs": ("v = symbols('v0:300'); e = sum(sin(a*b) for a, b in zip(v, v[1:]))", "e.subs([(a, a + 1) for a in v[:60]])"),
    "derivative, 12th": ("f = exp(-x**2/2)*sin(3*x)/(1 + x**2)", "diff(f, x, 12)"),
    "Taylor, two variables": ("f = exp(x*y)*cos(x + y)", "[diff(f, x, i, y, j).subs({x: 0, y: 0}) for i in range(9) for j in range(9)]"),
    "xreplace in 5,000 terms": ("e = expand((x + y + z + 1)**28)", "e.xreplace({x: t, y: x})"),
    "groebner, katsura 4": ("v = symbols('u0:5')", "groebner([v[0] + 2*sum(v[1:]) - 1] + [sum(v[abs(i)]*v[abs(m - i)] for i in range(-4, 5) if abs(m - i) < 5) - v[m] for m in range(4)], *v, order='grevlex')"),
    "groebner, cyclic 5": ("v = symbols('u0:5')", "groebner([sum(prod(v[(i + k) % 5] for k in range(d)) for i in range(5)) for d in range(1, 5)] + [prod(v) - 1], *v, order='grevlex')"),
    "a system of 4 conics": ("", "solve([x*y - 2, y*z - 6, x*z - 3], [x, y, z])"),
    "linear system of 60": ("v = symbols('v0:60')", "solve([sum(((i*j) % 7 + (i == j)*9)*v[j] for j in range(60)) - i for i in range(60)], v)"),
    "linear system with letters": ("v = symbols('v0:6'); c = symbols('c0:6')", "solve([sum((c[(i + j) % 6] if (i + 2*j) % 3 else 1)*v[j] for j in range(6)) - 1 for i in range(6)], v)"),
    "factor degree 100": ("p = expand(prod(x**10 + k*x**3 + k + 1 for k in range(1, 11)))", "factor(p)"),
    "factor, 4 symbols": ("p = expand((x*y + z*t + 1)**3*(x**2 - y*z + t)**3)", "factor(p)"),
    "roots of degree 60": ("p = Poly(sum((k % 7 - 3)*x**k for k in range(61)), x)", "p.nroots(n=20)"),
    "real roots of degree 60": ("p = Poly(sum((k % 7 - 3)*x**k for k in range(61)), x)", "p.real_roots()"),
    "Legendre polynomial 150": ("", "legendre(150, x)"),
    "Gauss-Legendre points": ("from sympy.integrals.quadrature import gauss_legendre", "gauss_legendre(24, 30)"),
    "spherical harmonics": ("p, w = symbols('p w', real=True)", "[Ynm(8, m, p, w).expand(func=True) for m in range(-8, 9)]"),
    "Wigner 3j": ("from sympy.physics.wigner import wigner_3j, gaunt", "[wigner_3j(20, 20, c, 5, -3, -2) for c in range(2, 41)]"),
    "Clebsch, 9j": ("from sympy.physics.wigner import wigner_9j", "wigner_9j(6, 6, 6, 6, 6, 6, 6, 6, 6, prec=64)"),
    "hydrogen, normalized": ("from sympy.physics.hydrogen import R_nl\nr = symbols('r', positive=True)", "[integrate(R_nl(n, 0, r)**2*r**2, (r, 0, oo)) for n in range(1, 6)]"),
    "ODE, constant coefficients": ("f = Function('f')", "dsolve(f(x).diff(x, 5) - 3*f(x).diff(x, 3) + 2*f(x).diff(x) - x**3*exp(2*x)*sin(x), f(x))"),
    "ODE, separable": ("f = Function('f')", "dsolve(f(x).diff(x) - (1 + f(x)**2)*x*exp(x), f(x))"),
    "ODE, power series": ("f = Function('f')", "dsolve(f(x).diff(x, 2) - x**2*f(x).diff(x) - f(x), f(x), hint='2nd_power_series_ordinary', n=14)"),
    "system of 3 ODEs": ("f, g, h = symbols('f g h', cls=Function)", "dsolve([f(t).diff(t) - f(t) - g(t), g(t).diff(t) - g(t) - 2*h(t), h(t).diff(t) - 3*h(t) - f(t)*0], [f(t), g(t), h(t)])"),
    "checkodesol": ("f = Function('f'); s = dsolve(f(x).diff(x, 3) - f(x) - sin(x), f(x))", "checkodesol(f(x).diff(x, 3) - f(x) - sin(x), s)"),
    "rsolve": ("n = symbols('n', integer=True); y = Function('y')", "rsolve(y(n + 3) - 6*y(n + 2) + 11*y(n + 1) - 6*y(n) - n**2*2**n, y(n))"),
    "series of a quotient": ("", "series(sin(x)*exp(x)/(cos(x) + x**2), x, 0, 16)"),
    "Pade by linear algebra": ("s = series(exp(x)*log(1 + x), x, 0, 17).removeO(); c = [s.coeff(x, k) for k in range(17)]", "Matrix(8, 8, lambda i, j: c[8 + i - j + 1] if 8 + i - j + 1 < 17 else 0).LUsolve(Matrix([-1]*8))"),
    "Fourier transform": ("a = symbols('a', positive=True)", "fourier_transform(x**4*exp(-a*x**2), x, y)"),
    "inverse Laplace": ("t = symbols('t', positive=True)", "inverse_laplace_transform((s0 + 3)/((s0**2 + 4)*(s0 + 1)**3) if False else (x + 3)/((x**2 + 4)*(x + 1)**3), x, t)"),
    "integral with parameters": ("a, b = symbols('a b', positive=True)", "integrate(x**3*exp(-a*x)*sin(b*x), (x, 0, oo))"),
    "integral of a rational function": ("", "integrate((x**7 + 3*x + 1)/((x**2 + 1)**3*(x - 2)**2*(x + 3)), x)"),
    "sin integral, 200 digits": ("", "N(Integral(sin(x)*exp(-x), (x, 0, 2)), 200)"),
    "Bessel functions, 500 digits": ("", "[besselj(n, Rational(7, 3)).evalf(500) for n in range(12)]"),
    "zeta zeros region": ("", "[zeta(Rational(1, 2) + I*k).evalf(60) for k in range(1, 25)]"),
    "pi, 100,000 digits": ("", "str(N(pi, 100000))[-50:]"),
    "exp(1) and log(2), 20,000 digits": ("", "str(N(E*log(2), 20000))[-50:]"),
    "gamma, 2,000 digits": ("", "str(gamma(Rational(1, 3)).evalf(2000))[-50:]"),
    "Bernoulli numbers": ("", "[bernoulli(n) for n in range(0, 400, 2)][-1]"),
    "factor an integer": ("", "factorint(10**38 + 1), factorint(2**137 - 1) if False else factorint(3**60 + 2)"),
    "quaternions and Pauli": ("from sympy.physics.quantum import TensorProduct\nfrom sympy.physics.matrices import msigma", "TensorProduct(*[msigma(i % 3 + 1) for i in range(7)])[:8, :8]"),
    "Christoffel symbols": ("r, th, M = symbols('r th M'); c = [t, r, th, p]\ng = diag(-(1 - 2*M/r), 1/(1 - 2*M/r), r**2, r**2*sin(th)**2); G = g.inv()\ndef gam(a, b, d):\n    return sum(G[a, e]*(diff(g[e, b], c[d]) + diff(g[e, d], c[b]) - diff(g[b, d], c[e])) for e in range(4))/2", "[[[simplify(gam(a, b, d)) for d in range(4)] for b in range(4)] for a in range(4)]"),
    "simplify a sum of fractions": ("e = sum(1/(x + k*y) for k in range(1, 9))", "simplify(e - together(e) + x/(x**2 - x*y))"),
    "nsimplify and rationals": ("", "[nsimplify(N(sqrt(k) + Rational(1, 3), 30), [sqrt(k)]) for k in (2, 3, 5, 7)]"),
    "poles: cot(3*x) from 0 to 2": ("", "N(Integral(cot(3*x), (x, 0, 2)))"),
    "poles: 1/(x**3 - x/2)": ("", "N(Integral(1/(x**3 - x/2), (x, -1, 2)))"),
    "exponential system": ("", "solve([exp(x) - y, x + y - 3], [x, y])"),
    "exponential system, two": ("", "solve([exp(2*x) + y - 5, 3*x - y + 1], [x, y])"),
}

SETUP = "from sympy import *\nx, y, z, t, p = symbols('x y z t p')\n"


def watch(process, seen):
    """The most memory that `process` had."""
    with contextlib.suppress(OSError, StopIteration):
        while process.poll() is None:
            for line in open(f"/proc/{process.pid}/status"):
                if line.startswith("RssAnon"):
                    seen[0] = max(seen[0], int(line.split()[1]))
            time.sleep(0.005)


def run(command, text, limit, env):
    p = subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, env=dict(os.environ, **env))
    seen = [0]
    threading.Thread(target=watch, args=(p, seen), daemon=True).start()
    try:
        out, err = p.communicate(text, timeout=limit)
    except subprocess.TimeoutExpired:
        p.kill()
        p.communicate()
        return None, None, seen[0] / 1024
    return out, err, seen[0] / 1024


def on_sympy(name, limit):
    out, _, mb = run([sys.executable, "-W", "ignore", __file__, "--one", name], "", limit, {"PYTHONHASHSEED": "0"})
    return (*json.loads(out), mb) if out else (math.inf, None, mb)


def one(name):
    before, code = PROBLEMS[name]
    names = {}
    exec(SETUP + before, names)
    start = time.perf_counter()
    value = eval(code, names)
    seconds = time.perf_counter() - start
    try:
        text = str(value)
    except Exception as e:
        text = repr(e)
    print(json.dumps([seconds, text]))


def on_rsympy(name, limit):
    before, code = PROBLEMS[name]
    steps = [["import", "*"]] + [["run", s] for s in (SETUP + before, f"_a = ({code})", "str(_a)")]
    out, err, mb = run([ASK], json.dumps(steps) + "\n", limit, {"RSYMPY_ASK_TIMES": "steps", "RSYMPY_ASK_LIMIT": "100000", "RUST_MIN_STACK": "268435456"})
    if out is None:
        return math.inf, None, mb
    times = [int(line) / 1e9 for line in err.split() if line.isdigit()]
    answer = next((json.loads(line) for line in reversed(out.splitlines()) if line.strip()), "no answer")
    got = answer[-1] if isinstance(answer, list) else answer
    answer = got["str"] if isinstance(got, dict) and "str" in got else str(got)
    return times[1] if len(times) > 1 else math.nan, answer, mb


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--only", default="")
    ap.add_argument("--limit", type=float, default=60)
    ap.add_argument("--ours", action="store_true")
    ap.add_argument("--out")
    ap.add_argument("--one", help=argparse.SUPPRESS)
    args = ap.parse_args()
    if args.one:
        return one(args.one)
    rows = []
    print(f"{'':36}{'SymPy s':>9}{'MB':>6}{'rsympy s':>10}{'MB':>6}{'faster':>9}")
    for name in PROBLEMS:
        if not re.search(args.only, name):
            continue
        ours, got, our_mb = on_rsympy(name, args.limit)
        theirs, want, mb = (math.nan, None, 0) if args.ours else on_sympy(name, args.limit)
        note = "" if want is None or want == got else f"  DIFFERENT {want[:70]!r} {str(got)[:70]!r}"
        print(f"{name:36}{theirs:9.3f}{mb:6.0f}{ours:10.4f}{our_mb:6.0f}{theirs / ours:8.1f}x{note}", flush=True)
        rows.append({"name": name, "sympy": theirs, "rsympy": ours, "sympy_mb": mb, "rsympy_mb": our_mb, "same": not note})
    both = [r for r in rows if math.isfinite(r["sympy"]) and math.isfinite(r["rsympy"])]
    if both:
        mean = math.exp(sum(math.log(r["sympy"] / r["rsympy"]) for r in both) / len(both))
        print(f"{len(rows)} problems, {sum(not r['same'] for r in rows)} different; {mean:.1f}x faster (geometric mean of {len(both)})")
    if args.out:
        pathlib.Path(args.out).write_text(json.dumps(rows, indent=1) + "\n")


if __name__ == "__main__":
    main()
