"""Differential vectors for `sympy.matrices.eigen` and what is built on it: eigenvalues, Jordan forms, matrix functions, inverses over any domain.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_eigen.py

Writes oracle/diff/core_eigen.json, replayed by
crates/rsympy-core/tests/diff_eigen.rs. The vectors are like those of
gen_diff_matrices.py, which runs them: the source of an expression, and the
sources of the matrices in it; the op `dotprodsimp` is `eval` in SymPy's
context manager of that name. Matrices come from the pools below or have a
chosen Jordan form, so that there are defective ones and ones with repeated,
irrational and complex eigenvalues. `EIGEN_COUNT` and `EIGEN_SEED` make a
larger or a different corpus. The cases of `oracle/slow/eigen.json` are left
out; `FIND_SLOW=1` finds them again, on an idle machine.
"""

import json
import os
import pathlib
import random
import signal
import subprocess
import sys

import sympy as sp

from sympy.matrices import dotprodsimp

import gen_diff_matrices as gm
from exprenc import write

SEEDS = ("0", "1", "3")
COUNT = int(os.environ.get("EIGEN_COUNT", "300"))
FIND = bool(os.environ.get("FIND_SLOW"))
SLOW = pathlib.Path(__file__).parent / "slow" / "eigen.json"
gm.LIMIT = 1 if FIND else 0  # (0 is no limit)
R = random.Random(int(os.environ.get("EIGEN_SEED", "20261224")))

CLASSES = ["Matrix"] * 4 + ["ImmutableMatrix", "SparseMatrix", "ImmutableSparseMatrix"]
INTS = ["0", "0", "1", "1", "2", "-1", "3", "-2", "5"]
RATS = INTS + ["Rational(1, 2)", "Rational(-2, 3)", "Rational(5, 4)"]
SYMS = ["0", "0", "1", "2", "x", "y", "-x", "x + 1", "r", "p", "-1"]
IRR = ["0", "1", "I", "1 + I", "-I", "sqrt(2)", "2", "1 - sqrt(2)", "0"]
WILD = ["0", "1", "sin(x)", "exp(x)", "sqrt(x)", "pi", "1/x", "y", "0", "2"]
FLOATS = ["0", "1", "1.5", "0.25", "-2.0", "0.1", "3", "0.0"]
MIXED_FLOATS = ["0", "1", "1.5", "x", "0.5", "2", "-1.0", "0"]
POOLS = [INTS, INTS, INTS, RATS, RATS, SYMS, IRR, WILD, FLOATS, FLOATS, MIXED_FLOATS]


def source(rows, cls=None):
    rows = [[e if isinstance(e, str) else sp.srepr(e) if isinstance(e, sp.Float) else str(e)
             for e in row] for row in rows]
    if not rows or not rows[0]:
        return f"{cls or 'Matrix'}({len(rows)}, 0, [])"
    return f"{cls or R.choice(CLASSES)}([{', '.join('[' + ', '.join(r) + ']' for r in rows)}])"


def jordan(n):
    """A matrix of a random Jordan form."""
    cells, left = [], n
    values = [sp.Integer(R.choice([-1, 0, 1, 2, 3])), sp.Rational(R.choice([1, 3, -1]), 2),
              R.choice([sp.Symbol("x"), sp.Integer(2), sp.Integer(1)])]
    while left:
        size = R.randint(1, min(left, 3))
        cells.append(sp.Matrix.jordan_block(size, R.choice(values)))
        left -= size
    j = sp.diag(*cells)
    p = sp.eye(n)
    for _ in range(R.randint(0, 3)):
        a, b = R.sample(range(n), 2) if n > 1 else (0, 0)
        if a != b:
            p[a, :] = p[a, :] + R.choice([1, -1, 2]) * p[b, :]
    return (p * j * p.inv()).applyfunc(sp.expand).tolist()


def square(n=None):
    n = n or R.choice([1, 2, 2, 2, 3, 3, 3, 4])
    if R.random() < 0.35:
        return source(jordan(n))
    pool = R.choice(POOLS)
    m = [[R.choice(pool) for _ in range(n)] for _ in range(n)]
    k = R.random()
    if k < 0.2:  # symmetric
        m = [[m[min(i, j)][max(i, j)] for j in range(n)] for i in range(n)]
    elif k < 0.35:  # block triangular
        h = R.randint(0, n)
        m = [["0" if i >= h > j else e for j, e in enumerate(row)] for i, row in enumerate(m)]
    return source(m)


def exact(n=None, pools=(INTS, RATS, INTS, IRR)):
    n = n or R.choice([2, 2, 3])
    if R.random() < 0.5:
        return source(jordan(n))
    pool = R.choice(pools)
    return source([[R.choice(pool) for _ in range(n)] for _ in range(n)])


def symmetric():
    n = R.choice([1, 2, 2, 3])
    m = [[R.choice(["0", "1", "-1", "2", "3", "p", "r", "I"][: R.choice([5, 5, 8])])
          for _ in range(n)] for _ in range(n)]
    for i in range(n):
        m[i][i] = R.choice(["2", "3", "4", "1", "0", "-3", "p"])
    if R.random() < 0.8:
        m = [[m[min(i, j)][max(i, j)] for j in range(n)] for i in range(n)]
    return source(m)


def shaped():
    pool = R.choice([INTS, INTS, RATS, ["0", "1", "2", "I", "1 + I"]])
    rows, cols = R.randint(1, 3), R.randint(1, 3)
    return source([[R.choice(pool) for _ in range(cols)] for _ in range(rows)])


def split(text):
    return [c.strip() for c in text.replace("\n", ";").split(";") if c.strip()]


# (weight, the matrices, the expressions)
DECKS = [
    (6, square, """
M.eigenvals(); M.eigenvals(multiple=True); M.eigenvals(rational=True); M.eigenvals(simplify=True)
M.eigenvals(multiple=True, simplify=True); M.eigenvals(cubics=False, error_when_incomplete=False)
M.eigenvals(simplify=factor); M.charpoly(); M.charpoly(x); M.charpoly('t'); M.charpoly(y).as_expr()
M.berkowitz_eigenvals(); M.charpoly(simplify=factor); M.is_nilpotent(); M.berkowitz_charpoly(z)"""),
    (7, square, """
M.eigenvects(); M.eigenvects(); M.eigenvects(simplify=True); M.eigenvects(chop=True)
M.left_eigenvects(); M.is_diagonalizable(); M.is_diagonalizable(reals_only=True)
M.is_diagonalizable(True); M.diagonalize(); M.diagonalize(sort=True); M.diagonalize(normalize=True)
M.diagonalize(reals_only=True)"""),
    (6, square, """
M.jordan_form(); M.jordan_form(); M.jordan_form(calc_transform=False); M.jordan_form(chop=True)
M.exp(); exp(M); M.log(); M**n; M**x; M**Rational(1, 2); M**(-1); M**-3; M**5; M.pow(4, method='jordan')
M.pow(3, method='cayley'); M.pow(7, method='mulsimp'); M.pow(6, method='multiply')
M.pow(x, method='cayley')"""),
    (5, square, """
M.inv(); M.inv(); M.inv(method='DM'); M.inv(method='DMNC'); M.det(method='domain-ge'); M.inv(method='GE')
M.connected_components_decomposition(); M.strongly_connected_components_decomposition()
M.strongly_connected_components_decomposition(lower=False); M.inv(method='ADJ'); M.I"""),
    (2, symmetric, """
M.is_positive_definite; M.is_positive_semidefinite; M.is_negative_definite
M.is_negative_semidefinite; M.is_indefinite"""),
    (3, shaped, """
M.singular_values(); M.condition_number(); M.singular_value_decomposition(); M.pinv(method='ED')
M.bidiagonalize(); M.bidiagonalize(upper=False); M.bidiagonal_decomposition()
M.bidiagonal_decomposition(upper=False); M.norm(2); M.norm(-2); M.pinv()"""),
    (3, exact, """
M.analytic_func(exp(x), x); M.analytic_func(x**2 + 1, x); M.analytic_func(sin(x*y), x)
M.analytic_func(log(x), x); M.analytic_func(sqrt(x), x); M.analytic_func(y, x); (x*M).exp()
(M*r).exp(); (M*x).eigenvals(); (M*x).jordan_form(); (M*x).inv(); M.exp().det(); M.log(simplify=False)
M.eigenvals()[1]; (M**100001).applyfunc(sign); M.log(simplify=simplify)"""),
]

FIXED = """
Matrix.companion(Poly(x**3 - 2*x + 5, x)); Matrix.companion(Poly(x + y, x)); Matrix.companion(x)
SparseMatrix.companion(Poly(x**2 + y*x + 1, x)); Matrix.companion(Poly(2*x**2 + 1, x))
Matrix.companion(Poly(1, x)); Matrix.companion(Poly(x*y + 1, x, y)); Matrix(0, 0, []).eigenvals()
Matrix(0, 0, []).eigenvals(multiple=True); Matrix(2, 3, [1]*6).eigenvals(); Matrix(2, 3, [1]*6).exp()
Matrix(2, 3, [1]*6).log(); Matrix(2, 3, [1]*6).jordan_form(); Matrix(2, 3, [1]*6).is_diagonalizable()
Matrix(2, 3, [1]*6).diagonalize(); Matrix(2, 3, [1]*6).is_positive_definite; Matrix(0, 0, []).condition_number()
Matrix(2, 3, [1]*6).inv(); Matrix(2, 3, [1]*6).charpoly(); Matrix(2, 3, [1]*6)**2
Matrix([[0, 1], [0, 0]])**n; Matrix([[0, 1], [0, 0]])**x; Matrix([[0, 1], [0, 0]])**Rational(1, 2)
Matrix([[0, 1], [0, 0]])**-x; Matrix([[2, 1], [0, 2]])**x; Matrix([[1, 1, 0], [0, 1, 1], [0, 0, 1]])**n
Matrix([[0, 1, 0], [0, 0, 1], [0, 0, 0]])**i; Matrix([[1, 1], [1, 0]])**n; Matrix([[cos(x), -sin(x)], [sin(x), cos(x)]]).eigenvals()
Matrix([[cos(x), -sin(x)], [sin(x), cos(x)]]).eigenvects(); Matrix([[x, y], [y, x]]).eigenvects()
Matrix([[0, r], [-r, 0]]).exp(); Matrix([[0, 1], [-1, 0]]).exp(); Matrix([[x, 0, 1], [0, x, 0], [0, 0, y]]).exp()
Matrix([[Float('1.5', 30), 1], [0, 2]]).jordan_form(); Matrix([[Float('1.5', 30), 1], [x, 2]]).eigenvects()
Matrix([[1.5]]).eigenvects(); Matrix([[1.5]]).eigenvals(); Matrix([[Float('0.1', 30), 1], [1, 0]]).eigenvals()
"""


def timeout(*_):
    EXPIRED.append(True)
    signal.setitimer(signal.ITIMER_VIRTUAL, 0.2)  # (some code swallows it)
    raise gm.Endless


EXPIRED = []  # not empty if the case at hand took too long


def cases():
    out = [["eval", c, []] for c in split(FIXED)]
    total = sum(w for w, _, _ in DECKS)
    for weight, make, deck in DECKS:
        order = []
        for _ in range(COUNT * weight // total):
            if not order:
                order = R.sample(split(deck), len(split(deck)))
            op = "eval" if R.random() < 0.9 else "dotprodsimp"
            out.append([op, order.pop(), [["M", make()]]])
    return out


def child(cs):
    for c in cs:
        EXPIRED.clear()
        v = run(*c)
        yield "slow" if EXPIRED else v


def run(op, code, names):
    if op == "dotprodsimp":
        with dotprodsimp(True):
            v = gm.run("eval", code, names)
        return v and dict(v, op=op)
    return gm.run(op, code, names)


def main():
    slow = set() if FIND else set(json.loads(SLOW.read_text()))
    unique = [c for k, c in {json.dumps(c): c for c in cases()}.items() if k not in slow]
    feed = json.dumps(unique)
    procs = [subprocess.Popen(
        [sys.executable, __file__, "--child"], env=dict(os.environ, PYTHONHASHSEED=seed),
        text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE) for seed in SEEDS]
    for proc in procs:  # (each child reads everything before it writes)
        proc.stdin.write(feed)
        proc.stdin.close()
    answers = [json.loads(proc.stdout.read()) for proc in procs]
    for proc in procs:
        assert proc.wait() == 0
    if FIND:
        slow = sorted(json.dumps(c) for c, *vs in zip(unique, *answers) if "slow" in vs)
        SLOW.write_text(json.dumps(slow, indent=1) + "\n")
        answers = [[None if v == "slow" else v for v in vs] for vs in answers]
    kept = [vs[0] for vs in zip(*answers) if vs[0] is not None and all(v == vs[0] for v in vs)]
    print(f"{len(unique)} cases, {len(kept)} with one answer")
    write("eigen", kept, __doc__.split("\n\n")[0].replace("\n", " "))


if __name__ == "__main__":
    if "--child" in sys.argv:
        signal.signal(signal.SIGVTALRM, timeout)
        json.dump(list(child(json.load(sys.stdin))), sys.stdout)
    elif os.environ.get("PYTHONHASHSEED") == "0":
        main()
    else:
        sys.exit(subprocess.call([sys.executable, __file__],
                                 env=dict(os.environ, PYTHONHASHSEED="0")))
