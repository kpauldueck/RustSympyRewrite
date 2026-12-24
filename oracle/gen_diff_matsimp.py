"""Differential vectors for what simplifies matrices: `cse`, `_cse_diff`, `nc_simplify`, `simplify`, `trigsimp`, `nfloat`, `powsimp`, definiteness, `is_convex`, `find_linear_recurrence`, and the matrix algorithms that simplify.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_matsimp.py

Writes oracle/diff/core_matsimp.json, replayed by
crates/rsympy-core/tests/diff_matsimp.rs. The vectors are Python source, as in
`gen_diff_matrices.py` (whose pools and runner this uses); the functions of
`FUNCTIONS`, which are not in `from sympy import *`, are called by their last
name. `MATSIMP_COUNT` and `MATSIMP_SEED` make a larger or a different corpus.
"""

import importlib
import json
import os
import random
import signal
import subprocess
import sys

import gen_diff_matrices as base
from exprenc import write
from sympy.parsing.sympy_parser import parse_expr

COUNT = int(os.environ.get("MATSIMP_COUNT", "700"))
R = random.Random(int(os.environ.get("MATSIMP_SEED", "8891")))
base.R = R

# (diff_matsimp.rs has its own copy)
FUNCTIONS = [
    "sympy.simplify._cse_diff._forward_jacobian",
    "sympy.simplify._cse_diff._forward_jacobian_cse",
    "sympy.simplify._cse_diff._forward_jacobian_norm_in_cse_out",
    "sympy.simplify._cse_diff._remove_cse_from_derivative",
    "sympy.simplify.simplify.nc_simplify",
    "sympy.simplify.simplify.dotprodsimp",
    "sympy.calculus.util.is_convex",
]

TREES = ["x", "y", "z", "x + y", "x - y", "x*y", "x**2", "2", "1", "0", "sin(x)", "cos(x + y)",
         "(x + y)**2", "x*y*z", "exp(x + y)", "1/(x + y)", "sqrt(x*y + 1)", "x + y + z", "-x - y",
         "(x + y)*(z - 1)", "sin(x + y)/(x + y)", "r + p", "p*r**2"]
TRIG = ["sin(x)**2 + cos(x)**2", "sin(x)*cos(x)", "sin(x)**2", "0", "1", "tan(x)*cos(x)", "x*sin(y)**2 + x*cos(y)**2",
        "cos(x)**2 - sin(x)**2", "sinh(x)**2 - cosh(x)**2", "x", "sin(x)/cos(x)"]
RATIONAL = ["(x**2 - 1)/(x - 1)", "1/x + 1/y", "x*(y + 1) - x*y", "0", "1", "x", "(x + y)**2 - x**2 - 2*x*y - y**2",
            "1/(x + 1) - 1/x", "sqrt(8)", "gamma(n + 1)/gamma(n)", "y", "x/(x - 1) - 1/(x - 1)"]
NUMBERS = ["1", "2", "0", "Rational(1, 3)", "sqrt(2)", "pi", "x/3", "x**2/7", "sin(1)", "f(Rational(1, 2))", "I/2", "1.25",
           "x**Rational(1, 2)", "exp(2)*x"]


def explicit(pool, rows=None, cols=None, cls=None):
    rows = rows if rows is not None else R.randint(1, 3)
    cols = cols if cols is not None else R.randint(1, 3)
    cls = cls or R.choice(base.CLASSES)
    rows = [", ".join(R.choice(pool) for _ in range(cols)) for _ in range(rows)]
    return f"{cls}([{', '.join('[' + r + ']' for r in rows)}])"


def vector(pool, n):
    if R.random() < 0.3:
        return explicit(pool, 1, n)
    return explicit(pool, n, 1)


ATOMS = ["A", "B", "A", "B", "A.T", "Inverse(A)", "A**2", "B**-1", "A**3", "A + B", "Identity(3)", "ZeroMatrix(3, 3)"]


def word(depth=2):
    """A square matrix expression with repeated parts."""
    n = R.randint(1, 4)
    parts = [word(depth - 1) if depth and R.random() < 0.25 else R.choice(ATOMS) for _ in range(n)]
    kind = R.random()
    if kind < 0.55:
        if R.random() < 0.3:
            parts.insert(0, R.choice(["x", "2", "-1", "-x*y"]))
        parts = [f"({p})" for p in parts] * R.choice([1, 1, 2, 3])
        code = "*".join(parts)
    elif kind < 0.75:
        code = " + ".join(parts)
    else:
        code = f"{R.choice(['MatMul', 'MatAdd'])}({', '.join(parts)})"
    if R.random() < 0.15:
        code = f"({code})**{R.choice(['2', '-1', '-2', '3'])}"
    return code


def cse_member():
    kind = R.random()
    if kind < 0.35:
        return explicit(TREES, cls=R.choice(base.CLASSES + ["ImmutableMatrix"]))
    if kind < 0.7:
        return word()
    if kind < 0.8:
        return R.choice(["A[0, 0]*A[0, 1] + A[0, 0]*A[0, 1]*A[0, 2]", "A[0, 0]**2", "A[1, 1] - x - y",
                         "Trace(A*B) + x + y", "Determinant(A)*(x + y)", "(A*v)[0, 0]", "G[i, j] + G[i, j]**2",
                         "Inverse(ImmutableMatrix([[x + y, 1], [1, x + y]]))", "G*H + (G*H).T", "HadamardProduct(A*B, A*B)"])
    return R.choice(TREES)


def cse_options():
    return "".join(o for o in [", optimizations='basic'", ", order='none'", ", ignore=(y,)", ", ignore=(A,)"]
                   if R.random() < 0.12)


def recurrence():
    return R.choice([
        "n**2", "2**n", "2*3**n + n", "fibonacci(n)", "lucas(n)", "x**n", "n*(n - 1)/2", "n**3 - n", "harmonic(n)", "factorial(n)",
        "(-1)**n + y", "x + n*y", "tribonacci(n)"])


def hermitian(n):
    """A symmetric matrix, often semidefinite."""
    pool = ["0", "1", "2", "3", "-1", "p", "Rational(1, 2)", "0", "4"]
    m = [[R.choice(pool) for _ in range(n)] for _ in range(n)]
    rows = [[m[min(a, b)][max(a, b)] for b in range(n)] for a in range(n)]
    code = f"{R.choice(base.CLASSES)}({rows})".replace("'", "")
    return f"({code})*({code}).T" if R.random() < 0.3 else code


def make():
    """One case: a source, and the matrices it names."""
    kind = R.choice(["cse"]*6 + ["jacobian"]*4 + ["nc"]*4 + ["simplify"]*3 + ["trig", "nfloat", "expr", "definite", "definite",
                    "convex", "recurrence", "recurrence", "algorithm", "algorithm"])
    if kind == "cse":
        members = [cse_member() for _ in range(R.randint(1, 3))]
        arg = f"[{', '.join(members)}]" if len(members) > 1 or R.random() < 0.5 else members[0]
        extra = cse_options()
        if R.random() < 0.15:
            extra += ", list=False"
        return f"cse({arg}{extra})", {}
    if kind == "jacobian":
        pool = TREES + (["Derivative(f(x), x)", "f(x + y)", "f(x)*(x + y)"] if R.random() < 0.4 else [])
        n = R.randint(1, 4)
        wrt = R.choice(["[x, y]", "(x, y, z)", "[x]", "Matrix([x, y])", "ImmutableMatrix([[z, x]])", "[x + y]", "x",
                        "[f(x), x]", "Matrix([[x, y], [z, r]])", "[r, p]"])
        v = vector(pool, n) if R.random() < 0.95 else explicit(pool, 2, 2)
        return R.choice([
            f"_forward_jacobian({v}, {wrt})", f"_forward_jacobian({v}, {wrt})",
            f"_forward_jacobian_norm_in_cse_out({v}, {wrt})", "_forward_jacobian_cse(cse(V)[0], cse(V)[1], " + wrt + ")",
            "_remove_cse_from_derivative(cse(V)[0], cse(V)[1])"]), {"V": v}
    if kind == "nc":
        return f"nc_simplify({word()}{R.choice(['', '', ', deep=False'])})", {}
    if kind == "simplify":
        m = explicit(R.choice([TRIG, RATIONAL, TREES]))
        return R.choice(["simplify(M)", "[M.simplify(), M]", "simplify(M, ratio=1)", "simplify(M*x)", "M.simplify(inverse=True)",
                         "simplify(M.T)"]), {"M": m}
    if kind == "trig":
        return R.choice(["trigsimp(M)", "trigsimp(M, method='fu')", "trigsimp(M, inverse=True)", "trigsimp(M, method='old')",
                         "trigsimp(M, method='combined')"]), {"M": explicit(TRIG)}
    if kind == "nfloat":
        return R.choice(["nfloat(M)", "nfloat(M, 5)", "nfloat(M, exponent=True)", "nfloat([M, x/3])", "nfloat({x/3: M}, dkeys=True)",
                         "nfloat(A*M[0, 0])"]), {"M": explicit(NUMBERS)}
    if kind == "expr":
        w = R.choice([word(), base.matrix_expr()])
        return R.choice(["simplify(W)", "powsimp(W)", "W.simplify()", "simplify(W[0, 0])", "factor_terms(W)", "expand(W)",
                         "simplify(Trace(W))"]).replace("W", f"({w})"), {}
    if kind == "definite":
        m = hermitian(R.randint(1, 4)) if R.random() < 0.8 else explicit(base.SYMS, 2, R.choice([2, 2, 3]))
        name = R.choice(["is_positive_definite", "is_positive_semidefinite", "is_negative_definite", "is_negative_semidefinite"])
        return f"M.{name}", {"M": m}
    if kind == "convex":
        f = R.choice(["x**2 + y**2", "x**2 - y**2", "x**2 + 2*x*y + y**2", "r**2 + p**4", "x*y", "exp(r) + p**2", "x + y",
                      "x**2*y", "r**4 + p**4 + r**2*p**2"])
        syms = "r, p" if "r" in f.replace("exp(r)", "r") and "x" not in f else "x, y"
        return f"is_convex({f}, {syms})", {}
    if kind == "recurrence":
        args = R.choice(["10", "8", "6, 2", "9, gfvar=x", "10, 2, x", "5", "7, gfvar=z", "0", "1"])
        start = R.choice(["0", "1"])
        return f"SeqFormula({recurrence()}, (n, {start}, oo)).find_linear_recurrence({args})", {}
    n = R.randint(2, 3)
    m = explicit(R.choice([RATIONAL, TREES, base.SYMS]), n, n)
    return R.choice(["M.det()", "M.det(method='berkowitz')", "M.det(method='lu')", "M.inv()", "M.rref()", "M.rank()", "M**2", "M**3",
                     "M.nullspace()", "dotprodsimp(M[0, 0]*M[1, 1] - M[0, 1])", "dotprodsimp(M[0, 0]/M[1, 1] + M[0, 1]*x, withsimp=True)",
                     "M.echelon_form()", "M.equals(M.T)", "M.LUsolve(M)"]), {"M": m}


def child():
    signal.signal(signal.SIGVTALRM, base.timeout)
    for name, source in base.PRELUDE:
        base.BASE[name] = parse_expr(source, base.BASE, transformations=())
    base.BASE["f"] = parse_expr("Function('f')", transformations=())
    for path in FUNCTIONS:
        module, name = path.rsplit(".", 1)
        base.BASE[name] = getattr(importlib.import_module(module), name)
    json.dump([base.run(*c) for c in json.load(sys.stdin)], sys.stdout)


def main():
    cases = {}
    while len(cases) < COUNT:
        code, names = make()
        cases[json.dumps([code, names])] = ("eval", code, list(names.items()))
    feed = json.dumps(list(cases.values()))
    procs = [subprocess.Popen([sys.executable, __file__, "--child"], env=dict(os.environ, PYTHONHASHSEED=seed),
                              text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE) for seed in base.SEEDS]
    for proc in procs:  # (each child reads everything before it writes)
        proc.stdin.write(feed)
        proc.stdin.close()
    answers = [json.loads(proc.stdout.read()) for proc in procs]
    for proc in procs:
        assert proc.wait() == 0
    kept = [vs[0] for vs in zip(*answers) if vs[0] is not None and all(v == vs[0] for v in vs)]
    print(f"{len(cases)} cases, {len(kept)} with one answer")
    write("matsimp", kept, __doc__.split("\n\n")[0].replace("\n", " "))


if __name__ == "__main__":
    if "--child" in sys.argv:
        child()
    elif os.environ.get("PYTHONHASHSEED") == "0":
        main()
    else:
        sys.exit(subprocess.call([sys.executable, __file__], env=dict(os.environ, PYTHONHASHSEED="0")))
