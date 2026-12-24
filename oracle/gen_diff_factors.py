"""Differential vectors for `DFT`, the `Factorization` classes, `MatrixSolve` and the known facts of `sympy.assumptions`.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_factors.py

Writes oracle/diff/core_factors.json, replayed by
crates/rsympy-core/tests/diff_factors.rs. The vectors are those of
gen_diff_matrices.py (sources with the names of its `PRELUDE`), with the
names of `NAMES` besides. Every template of that file for one or two matrix
expressions is filled with the new classes; the only cases kept are those
that SymPy answers alike under all the hash seeds.
"""

import importlib
import json
import os
import random
import signal
import subprocess
import sys

import gen_diff_matrices as matrices
from exprenc import write

# (diff_factors.rs has its own copy)
NAMES = {
    "sympy.matrices.expressions.fourier": "DFT IDFT",
    "sympy.matrices.expressions.factorizations":
        "Factorization LofLU UofLU LofCholesky UofCholesky QofQR RofQR EigenVectors EigenValues UofSVD SofSVD VofSVD "
        "lu qr eig svd",
    "sympy.codegen.matrix_nodes": "MatrixSolve",
    "sympy.assumptions.assume": "UndefinedPredicate AppliedPredicate",
    "sympy.assumptions.wrapper": "AssumptionsWrapper",
    "sympy.assumptions.facts":
        "get_known_facts get_number_facts get_matrix_facts get_known_facts_keys single_fact_lookup "
        "ask_full_inference generate_known_facts_dict",
    "sympy.assumptions.ask_generated": "get_known_facts_dict",
}
FACTORS = NAMES["sympy.matrices.expressions.factorizations"].split()[:12]

R = random.Random(20261224)

THREE = (["DFT(3)", "IDFT(3)", "DFT(3)*IDFT(3)", "IDFT(3)*DFT(3)", "DFT(3)**2", "DFT(3)*DFT(3)", "DFT(3).I", "2*DFT(3) + A",
          "MatrixSolve(A, B)", "MatrixSolve(Matrix([[1, x, 0], [0, 1, 0], [y, 0, 1]]), Matrix([[x, 1, 0], [0, 1, y], [0, 0, x]]))"]
         + [f"{f}(A)" for f in FACTORS])
SYMBOLIC = ["DFT(n)", "IDFT(n)", "DFT(n)*IDFT(n)*G", "MatrixSolve(G, H)", "MatrixSolve(G, X)*Y"] + [f"{f}(G)" for f in FACTORS]
OTHER = ["DFT(0)", "DFT(1)", "IDFT(2)", "DFT(4)", "DFT(x)", "LofLU(X)", "QofQR(C)", "LofLU(A*B)", "UofSVD(G + H)", "MatrixSolve(A, v)",
         "MatrixSolve(G, X)", "MatrixSolve(E2, Matrix([x, 1]))"]
SPECIAL = ["DFT(-1)", "DFT(2.0)", "DFT(x + I)", "DFT(I)", "IDFT(Rational(1, 2))", "DFT()", "DFT(1, 2)", "LofLU()", "LofLU(A, B)", "LofLU(3)",
           "LofLU(3).shape", "Factorization(A).predicates", "MatrixSolve(A)", "lu(A)", "qr(A)", "eig(A)", "svd(A)", "lu(3)",
           "get_number_facts(y)", "get_matrix_facts(y)", "get_known_facts()", "get_known_facts_keys()", "get_known_facts_dict()",
           "single_fact_lookup([Q.even, Q.odd, Q.integer], (Q.even >> Q.integer) & ~(Q.even & Q.odd))",
           "single_fact_lookup([], true)", "single_fact_lookup([Q.even], true)", "single_fact_lookup([Q.even, Q.even], false)",
           "generate_known_facts_dict([Q.even(x), Q.odd(x), Q.zero(x)], Implies(Q.even(x), ~Q.odd(x)) & Implies(Q.zero(x), Q.even(x)))",
           "generate_known_facts_dict([Q.zero(y), Q.odd(y), Q.even(y), Q.integer(y), Q.prime(y)], get_number_facts(y))",
           "ask_full_inference(Q.even(x), Q.zero(x), get_number_facts(x))", "ask_full_inference(~Q.even(x), Q.zero(x), get_number_facts(x))",
           "ask_full_inference(Q.prime(x), Q.even(x), get_number_facts(x))", "ask_full_inference(true, true, true)",
           "ask_full_inference(true, true, false)", "Predicate('P').handler", "Predicate('P').name", "Q.real.name", "Predicate('P')(x, y)",
           "sorted([x, y, 3, x**2], key=str)", "sorted([10, 9, 'a', x], key=str, reverse=True)", "sorted([[1, 2], [], [3]], key=len)",
           "sorted([[1, 2], [], [3], [4, 5]], key=len, reverse=True)", "hasattr(AssumptionsWrapper, '_eval_is_real')",
           "hasattr(Symbol, 'is_real')", "hasattr(Basic, 'args')"]
PREDICATES = """symmetric invertible orthogonal unitary fullrank positive_definite upper_triangular lower_triangular
diagonal integer_elements real_elements complex_elements square normal triangular unit_triangular singular""".split()
FACTS = ["true", "Q.invertible(A)", "Q.real_elements(A)", "Q.complex_elements(A)", "Q.orthogonal(A)", "Q.integer_elements(A)", "Q.diagonal(A)"]


def cases():
    for code in THREE + SYMBOLIC + OTHER + SPECIAL:
        yield "eval", code, []
        yield "print", code, []
    unary, binary = matrices.split(matrices.UNARY), matrices.split(matrices.BINARY)
    unary += ["Z.n", "Z.arg", "Z.predicates", "Z.matrix", "Z.vector", "Z.diff(y)", "Z.valid_index(0, 0)"]
    order = []
    for code in unary * 3:
        if not order:
            order = R.sample(THREE + SYMBOLIC + OTHER, len(THREE + SYMBOLIC + OTHER))
        yield "eval", code, [["Z", order.pop()]]
    for code in binary:
        z, w = R.sample(THREE, 2)
        yield "eval", code, [["Z", z], ["W", R.choice([w, "A", "B"])]]
        yield "eval", code, [["Z", R.choice(["G", "H"])], ["W", R.choice(SYMBOLIC)]]
    for name in ["DFT(3)", "IDFT(n)", "DFT(1)", "LofLU(X)", "MatrixSolve(A, B)"] + [f"{f}(A)" for f in FACTORS]:
        for p in PREDICATES:
            yield "eval", f"ask(Q.{p}({name}), {R.choice(FACTS)})", []


def main():
    feed = json.dumps(list({json.dumps(c): c for c in cases()}.values()))
    procs = [subprocess.Popen([sys.executable, __file__, "--child"], env=dict(os.environ, PYTHONHASHSEED=seed),
                              text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE) for seed in matrices.SEEDS]
    for proc in procs:  # (each child reads everything before it writes)
        proc.stdin.write(feed)
        proc.stdin.close()
    answers = [json.loads(proc.stdout.read()) for proc in procs]
    for proc in procs:
        assert proc.wait() == 0
    kept = [vs[0] for vs in zip(*answers) if vs[0] is not None and all(v == vs[0] for v in vs)]
    write("factors", kept, __doc__.split("\n\n")[0])


def child():
    signal.signal(signal.SIGVTALRM, matrices.timeout)
    base = matrices.BASE
    for name, source in matrices.PRELUDE:
        base[name] = matrices.parse_expr(source, base, transformations=())
    for module, names in NAMES.items():
        for name in names.split():
            base[name] = getattr(importlib.import_module(module), name)
    json.dump([matrices.run(*c) for c in json.load(sys.stdin)], sys.stdout)


if __name__ == "__main__":
    child() if "--child" in sys.argv else main()
