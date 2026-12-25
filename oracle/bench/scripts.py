"""Python scripts as people write them, on both sides.

    python oracle/bench/scripts.py [--only REGEX] [--ask PATH] [--rounds N]

CPython runs each script with SymPy already imported and its cache empty;
rsympy runs it in a session (`examples/ask.rs`) whose names are there already.
What the scripts print has to be the same; the times are the best of N rounds.
Exit code 1 if a script prints something else. Build rsympy's side first, on
an idle machine: `cargo build --release -p rsympy --example ask`.
"""

import argparse
import contextlib
import io
import json
import os
import pathlib
import re
import subprocess
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent
ASK = HERE.parents[1] / "target/release/examples/ask"

SCRIPTS = {
    "loops over numbers": """
total = 0
for i in range(30000):
    if i % 3 == 0 or i % 5 == 0:
        total += i * i % 7
print(total)
""",
    "sieve in a list": """
n = 20000
sieve = [True] * n
sieve[0] = sieve[1] = False
for i in range(2, int(n ** 0.5) + 1):
    if sieve[i]:
        for j in range(i * i, n, i):
            sieve[j] = False
print(sum(1 for p in sieve if p))
""",
    "recursive function": """
def fib(n):
    return n if n < 2 else fib(n - 1) + fib(n - 2)
print(fib(18))
""",
    "words in a dict": """
text = "the quick brown fox jumps over the lazy dog and the cat sees the fox " * 60
count = {}
for word in text.split():
    count[word] = count.get(word, 0) + 1
for word, n in sorted(count.items(), key=lambda p: (-p[1], p[0]))[:4]:
    print(f"{word:>6} {n:4d}")
""",
    "a class of vectors": """
class Vec:
    def __init__(self, x, y):
        self.x, self.y = x, y
    def __add__(self, other):
        return Vec(self.x + other.x, self.y + other.y)
    def dot(self, other):
        return self.x * other.x + self.y * other.y
    def __repr__(self):
        return f"Vec({self.x}, {self.y})"
v = Vec(0, 0)
for i in range(3000):
    v = v + Vec(i, -i)
    if v.dot(v) < 0:
        print("never")
print(v)
""",
    "matrix product by hand": """
n = 14
a = [[i + j for j in range(n)] for i in range(n)]
b = [[i * j + 1 for j in range(n)] for i in range(n)]
c = [[sum(a[i][k] * b[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
print(c[3][5], sum(map(sum, c)))
""",
    "queue of a search": """
from collections import deque
def neighbours(p):
    x, y = p
    for dx, dy in ((1, 0), (0, 1), (-1, 0), (0, -1)):
        if 0 <= x + dx < 30 and 0 <= y + dy < 30 and (x + dx) * (y + dy) % 7 != 3:
            yield x + dx, y + dy
seen, queue = {(0, 0): 0}, deque([(0, 0)])
while queue:
    p = queue.popleft()
    for q in neighbours(p):
        if q not in seen:
            seen[q] = seen[p] + 1
            queue.append(q)
print(len(seen), max(seen.values()))
""",
    "Taylor polynomial by hand": """
x = symbols('x')
f = exp(sin(x))
total, d = S.Zero, f
for n in range(7):
    total += d.subs(x, 0) * x**n / factorial(n)
    d = diff(d, x)
print(total)
""",
    "Newton's method": """
x = symbols('x')
f = x**3 - 2*x - 5
step = lambdify(x, x - f / f.diff(x))
g = 2.0
for _ in range(20):
    g = step(g)
print(round(g, 10), [f.subs(x, k) for k in range(5)])
""",
    "walk over a tree": """
x, y, z = symbols('x y z')
def depth(e):
    return 1 + max((depth(a) for a in e.args), default=0)
def count(e, cls):
    return isinstance(e, cls) + sum(count(a, cls) for a in e.args)
e = expand((x + 2*y - z)**6) + sin(x*y)**2 / (1 + cos(z))
print(depth(e), count(e, Symbol), count(e, Pow), len(e.free_symbols))
""",
    "rules on a tree": """
x, y = symbols('x y')
def rewrite(e):
    if e.is_Atom:
        return e
    args = [rewrite(a) for a in e.args]
    if e.is_Add:
        return Add(*sorted(args, key=default_sort_key))
    if e.is_Pow and args[1] == 2 and isinstance(args[0], sin):
        return 1 - cos(args[0].args[0])**2
    return e.func(*args)
e = sum(sin(k*x)**2 * y**k for k in range(1, 25))
print(rewrite(e).subs({x: 0, y: 1}), rewrite(e).count_ops())
""",
    "table of integrals": """
x = symbols('x')
for f in (x**3, sin(x), exp(2*x), 1/x, x*cos(x), 1/(1 + x**2)):
    F = integrate(f, x)
    print(f, '->', F, simplify(diff(F, x) - f) == 0)
""",
    "equations in a loop": """
x, a = symbols('x a')
for k in range(1, 9):
    r = solve(x**2 - (k + 1)*x + k, x)
    print(k, r, sum(r), prod(r))
print(solve(a*x**2 - 4, x))
""",
    "primes and factors": """
found = []
for n in range(2, 1500):
    if isprime(n) and isprime(n + 2):
        found.append((n, n + 2))
print(len(found), found[-1], [factorint(k) for k in range(90, 100)])
""",
    "small matrices": """
t = symbols('t')
out = []
for k in range(1, 9):
    m = Matrix([[k, 1], [t, k + 1]])
    out.append((m.det(), m.trace(), (m*m)[0, 1]))
print(out)
print(Matrix(3, 3, lambda i, j: Rational(1, i + j + 1)).inv())
""",
}


def in_sympy(code):
    import sympy
    from sympy.core.cache import clear_cache

    names = {}
    exec("from sympy import *", names)
    clear_cache()
    body = compile(code, "script", "exec")
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        start = time.perf_counter_ns()
        exec(body, names)
        taken = time.perf_counter_ns() - start
    return out.getvalue(), taken


def in_rsympy(ask, code, rounds):
    # (the first line makes the names, each other is only the script, as in a
    # Python that has imported SymPy)
    wrapped = "exec(" + repr(code) + ")"
    start = [["import", "*"]]
    env = dict(os.environ, RSYMPY_ASK_TIMES="1", RSYMPY_ASK_LIMIT="60")
    lines = [start + [["run", "1"]]] + [start + [["run", wrapped]]] * rounds
    r = subprocess.run([ask], input="".join(json.dumps(x) + "\n" for x in lines), text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=env)
    times = [int(t) for t in r.stderr.split("\n") if t.strip().isdigit()]
    answers = [json.loads(line)[-1] for line in r.stdout.split("\n")[1:rounds + 1]]
    shown = [(a or {}).get("printed", json.dumps(a)) for a in answers]
    return list(zip(shown, times[1:]))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--only", default="")
    parser.add_argument("--ask", default=str(ASK))
    parser.add_argument("--rounds", type=int, default=5)
    args = parser.parse_args()
    wrong = 0
    print(f"{'':28}{'SymPy ms':>10}{'rsympy ms':>11}{'faster':>9}")
    for name, code in SCRIPTS.items():
        if not re.search(args.only, name):
            continue
        want = [in_sympy(code) for _ in range(args.rounds)]
        got = in_rsympy(args.ask, code, args.rounds)
        s, r = (min(t for _, t in side) / 1e6 for side in (want, got))
        print(f"{name:28}{s:10.2f}{r:11.2f}{s / r:8.1f}x")
        if got[0][0] != want[0][0]:
            wrong += 1
            print(f"  DIFFERS\n  sympy  {want[0][0]!r}\n  rsympy {got[0][0]!r}")
    sys.exit(bool(wrong))


if __name__ == "__main__":
    main()
