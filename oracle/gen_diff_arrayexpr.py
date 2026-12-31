"""Differential vectors for sympy.tensor.array.expressions: products,
contractions, diagonals, permutations and sums of symbolic arrays and
matrices, in canonical form or not, and the conversions between them, matrix
expressions and indexed expressions.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_arrayexpr.py

Writes oracle/diff/core_arrayexpr.json, replayed by
crates/rsympy-core/tests/diff_arrayexpr.rs. Each vector is Python code for
`parse_expr(code, LOCALS, transformations=())`.
"""

import random
import re
import warnings

import sympy as sp
from sympy.parsing.sympy_parser import parse_expr
from sympy.tensor.array import arrayop
from sympy.tensor.array.expressions import (
    array_expressions, arrayexpr_derivatives, from_array_to_indexed,
    from_array_to_matrix, from_indexed_to_array, from_matrix_to_array)

from exprenc import _Encoder, vector, write

warnings.simplefilter("ignore")
R = random.Random(20251224)
k = sp.Symbol("k")
LOCALS = {n: sp.Symbol(n) for n in "kijlpq"}
SQUARE = list("ABCMN")
VECTORS = list("abcxy")
LOCALS.update({n: sp.MatrixSymbol(n, k, k) for n in SQUARE})
LOCALS.update({n: sp.MatrixSymbol(n, k, 1) for n in VECTORS})
LOCALS["I_"] = sp.Identity(k)
LOCALS["I1"] = sp.Identity(1)
LOCALS["T"] = array_expressions.ArraySymbol("T", (k, k, k))
LOCALS["U"] = array_expressions.ArraySymbol("U", (2, 3))
FUNCTIONS = [
    (array_expressions, "ArraySymbol ArrayElement ZeroArray OneArray ArrayTensorProduct ArrayAdd PermuteDims "
     "ArrayDiagonal ArrayContraction ArrayElementwiseApplyFunc Reshape _array_tensor_product _array_add "
     "_array_contraction _array_diagonal _permute_dims nest_permutation _EditArrayContraction _ArgE _IndPos"),
    (arrayop, "Flatten"),
    (from_array_to_matrix, "convert_array_to_matrix _remove_trivial_dims _array2matrix"),
    (from_matrix_to_array, "convert_matrix_to_array"),
    (from_array_to_indexed, "convert_array_to_indexed"),
    (from_indexed_to_array, "convert_indexed_to_array"),
    (arrayexpr_derivatives, "array_derive"),
]
for module, names in FUNCTIONS:
    LOCALS.update({n: getattr(module, n) for n in names.split()})


class Encoder(_Encoder):
    def _print_Permutation(self, p):
        return f"Permutation({p.array_form}, {p.size})"


    def _print_ImmutableDenseMatrix(self, m):
        items = "".join(self._print(i) + ", " for i in m.flat())
        return f"ImmutableDenseMatrix({m.rows}, {m.cols}, ({items}))"

    def _print_ImmutableDenseNDimArray(self, a):
        items = "".join(self._print(i) + ", " for i in a._array)
        shape = ", ".join(map(str, a.shape)) + ("," if len(a.shape) == 1 else "")
        return f"ImmutableDenseNDimArray(({items}), ({shape}))"


def show(o):
    if isinstance(o, sp.Basic):
        return Encoder({"order": "none"}).doprint(o)
    if o is None or isinstance(o, (bool, int)):
        return repr(o)
    if isinstance(o, str):
        return "'" + o + "'"
    if isinstance(o, (list, tuple)):
        items = ", ".join(map(show, o))
        return f"[{items}]" if isinstance(o, list) else f"({items})"
    raise TypeError(f"cannot show a {type(o)}")


def ev(code):
    text = show(parse_expr(code, LOCALS, transformations=()))
    seen = {}
    return re.sub(r"dummy_index=(\d+)", lambda m: f"dummy_index={seen.setdefault(m[1], len(seen))}", text)


# The shape of each, "k" or "1".
POOL = {**{n: "kk" for n in SQUARE}, **{n: "k1" for n in VECTORS},
        **{n + ".T": "1k" for n in VECTORS}, "A.T": "kk", "I_": "kk", "I1": "11", "T": "kkk",
        "OneArray(1)": "1", "x.T*y": "11", "2": "", "p": "", "A*B": "kk", "a*b.T": "kk"}
COMMON = SQUARE + VECTORS


def factors(n):
    names = [R.choice(COMMON if R.random() < 0.75 else list(POOL)) for _ in range(n)]
    return names, "".join(POOL[i] for i in names)


def groups(shape, n, sizes=(2, 2, 2, 3)):
    """Up to n disjoint groups of axes of one length."""
    left = list(range(len(shape)))
    out = []
    for _ in range(n):
        size = R.choice(sizes)
        of = R.choice("kkk1")
        axes = [i for i in left if shape[i] == of]
        if len(axes) < size:
            continue
        g = R.sample(axes, size)
        left = [i for i in left if i not in g]
        out.append(tuple(g))
    return out


def rest(shape, gs):
    return "".join(c for i, c in enumerate(shape) if not any(i in g for g in gs))


def array(depth=2):
    """An array expression and its shape."""
    c = "" if R.random() < 0.8 else "class"
    pick = R.random()
    if depth == 0 or pick < 0.2:
        names, shape = factors(R.randint(1, 4))
        f = "_array_tensor_product" if not c else "ArrayTensorProduct"
        return f"{f}({', '.join(names)})", shape
    e, shape = array(depth - 1)
    if pick < 0.6:
        gs = groups(shape, R.randint(1, 3))
        if not gs:
            return e, shape
        f = "_array_contraction" if not c else "ArrayContraction"
        return f"{f}({', '.join([e, *map(str, gs)])})", rest(shape, gs)
    if pick < 0.75:
        gs = groups(shape, R.randint(1, 2))
        if not gs:
            return e, shape
        f = "_array_diagonal" if not c else "ArrayDiagonal"
        return f"{f}({', '.join([e, *map(str, gs)])})", rest(shape, gs) + "".join(shape[g[0]] for g in gs)
    if pick < 0.93:
        p = R.sample(range(len(shape)), len(shape))
        if not p:
            return e, shape
        f = "_permute_dims" if not c else "PermuteDims"
        return f"{f}({e}, {p})", "".join(shape[i] for i in p)
    other = [n for n, s in POOL.items() if s == shape]
    if len(shape) == 4:
        other = [f"_array_tensor_product({R.choice(SQUARE)}, {R.choice(SQUARE)})"] if shape == "kkkk" else []
    if not other:
        return e, shape
    f = "_array_add" if not c else "ArrayAdd"
    return f"{f}({e}, {R.choice(other)})", shape


def matrix(depth=3):
    """A k*k matrix expression."""
    if depth == 0:
        return R.choice(SQUARE + ["A.T", "a*b.T", "I_"])
    a, b = matrix(depth - 1), matrix(depth - 1)
    return R.choice([
        "{a}*{b}", "{a}*{b}", "{a} + {b}", "({a}).T", "HadamardProduct({a}, {b})", "2*{a}", "Trace({a})*{b}",
        "({a})**2", "HadamardPower({a}, 3)", "({a}).applyfunc(sin)", "({a})*DiagMatrix(a)", "p*({a} - {b})",
    ]).format(a=a, b=b)


def indexed():
    names = "ijlpq"
    terms = []
    for _ in range(R.randint(1, 3)):
        term = "*".join(f"{R.choice(SQUARE)}[{R.choice(names)}, {R.choice(names)}]" for _ in range(R.randint(1, 3)))
        if R.random() < 0.15:
            term += f"*KroneckerDelta({R.choice(names)}, {R.choice(names)})"
        terms.append(term)
    return R.choice(terms) if R.random() < 0.7 else " + ".join(terms)


def cases():
    out = []
    for _ in range(420):
        e, shape = array(R.randint(1, 3))
        out.append(e)
        out.append(f"convert_array_to_matrix({e})")
        pick = R.random()
        if pick < 0.2:
            out.append(f"{e}.shape")
            out.append(f"_remove_trivial_dims({e})")
        elif pick < 0.4:
            out.append(f"convert_array_to_indexed({e}, {str(list('ijlpqijlpqijlpqij'[:len(shape)])).replace(chr(39), '')})")
        elif pick < 0.55:
            out.append(f"array_derive({e}, {R.choice('AMaxT')})")
        elif pick < 0.65:
            out.append(f"{e}.doit()")
        elif pick < 0.75:
            out.append(f"str({e})")
    for _ in range(160):
        m = matrix(R.randint(1, 3))
        out.append(f"convert_matrix_to_array({m})")
        out.append(f"convert_array_to_matrix(convert_matrix_to_array({m}))")
        if R.random() < 0.3:
            out.append(f"diff({m}, {R.choice('AMax')})")
    for _ in range(120):
        e = indexed()
        out.append(f"convert_indexed_to_array({e})")
        v = R.sample("ijlpq", R.randint(1, 2))
        out.append(f"convert_indexed_to_array(Sum({e}, {', '.join(f'({i}, 0, k - 1)' for i in v)}))")
        out.append(f"convert_indexed_to_array({e}, [{', '.join(R.sample('ijlpq', 2))}])")
    out += [
        "U[0, 1]", "T[i, 0, l]", "ArrayTensorProduct(U, U)", "U[2, 0]", "U[0]", "U[-1, 0]", "U.as_explicit()", "T.as_explicit()", "ZeroArray(2, 2).as_explicit()",
        "OneArray(2, 2).as_explicit()", "ZeroArray()", "OneArray()", "OneArray(2, k)[1, i]", "T[i, j, l]", "T[i, j, l].diff(T[p, j, l])",
        "T[i, j, l].diff(T[i, j, l])", "(2*T[i, j, l]**2).diff(T[i, j, l])", "Reshape(U, (3, 2))", "Reshape(U, (3, 3))",
        "Reshape(U, (6,)).as_explicit()", "Reshape(A, (k**2,))", "Reshape(A, (k**2,)).shape",
        "convert_array_to_indexed(Reshape(U, (3, 2)), [i, j])", "convert_array_to_indexed(Reshape(T, (k**2, k)), [i, j])",
        "ArrayTensorProduct(U, U).as_explicit()", "_array_contraction(ArrayTensorProduct(U, U), (0, 2)).as_explicit()",
        "PermuteDims(U, [1, 0]).as_explicit()", "ArrayAdd(U, U).as_explicit()", "_array_contraction(A, (0, 1))*1",
        "_array_contraction(A, (0, 1))*2", "tensorproduct(A, B)", "tensorcontraction(A, (0, 1))",
        "tensordiagonal(A, (0, 1))", "permutedims(A, [1, 0])", "ArrayContraction(A, (0, 5))", "ArrayDiagonal(A, (0,))",
        "_array_diagonal(tensorproduct(A, a), (0, 3))", "ArrayAdd(A, a)", "ArrayAdd(A, T)", "PermuteDims(A, [0, 1, 2])",
        "str(T[i, 0, l])",
        "PermuteDims(T, index_order_old='ijk', index_order_new='kij')",
    ]
    for a in ["[1, p]", "[[1, p], [q, 2]]", "[[1, p, 2]]", "[[[1, 2], [3, 4]], [[5, 6], [7, p**2/3]]]", "[[[1], [2]]]",
              "[[[[1, 2], [3, 4]]]]", "[[[1, 2, 3]], [[3, 4, 5]]]", "5", "[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]", "[[1], [2]]",
              "[[[[p, 1/p], [3, 4]], [[1, 2], [3, p]]], [[[1, 2], [3, 4]], [[1, 2], [3, 4]]]]"]:
        out.append(f"Array({a})")
    for _ in range(60):
        e, _ = array(R.randint(1, 3))
        for f in ["to_array_contraction()", "get_contraction_indices()", "number_of_diagonal_indices"]:
            out.append(f"_EditArrayContraction({e}).{f}")
        for f in ["args_with_ind", "get_contraction_indices_to_ind_rel_pos()", "get_args_with_index(0)",
                  "get_mapping_for_index(0)", "count_args_with_index(None)", "get_new_contraction_index()"]:
            out.append(f"str(_EditArrayContraction({e}).{f})")
    out += [
        "list(_IndPos(1, 2))", "str(_ArgE(A, [None, 3]))", "str(_ArgE(T))", "_ArgE(T).indices",
        "list(Flatten(Array([[1, p], [q, 2]])))", "list(Flatten([[1, p], [q, 2]]))", "list(Flatten(Matrix([[1, p], [q, 2]])))",
        "list(Flatten((1, p, 3)))", "str(Flatten(Array([[1, p], [q, 2]])))", "Flatten(5)", "Flatten(p)",
        "list(Flatten(Array({3: p}, (2, 3))))", "PermuteDims(T, [[0, 2]])", "PermuteDims(T, [[0, 4]])",
        "PermuteDims(T, [[0, 1]])", "_permute_dims(tensorproduct(A, B), [[0, 3]])", "PermuteDims(T, [[0, 1], [1, 2]])",
        "_permute_dims(tensorproduct(A, B), [[0, 1], [2, 3]])", "_permute_dims(tensorproduct(A, B), [[3, 0, 2]])",
        "diff(ImmutableMatrix([[p, q**2], [p*q, 1]]), p)", "diff(ImmutableMatrix([[p, q**2], [p*q, 1]]), q, 2)", "diff(ImmutableMatrix([[1, 2]]), p)",
        "Derivative(ImmutableMatrix([[p, q**2], [p*q, 1]]), p).doit()",
        "diff(ImmutableMatrix([[p, q**2], [p*q, 1]]), q)", "diff(ImmutableMatrix([[p, q**2]]), p, q)",
    ]
    return list(dict.fromkeys(out))


PRINTERS = {
    "latex": sp.latex,
    "latex inline": lambda e: sp.latex(e, mode="inline"),
    "latex (": lambda e: sp.latex(e, mat_delim="("),
    "latex array": lambda e: sp.latex(e, mat_str="array"),
    "pretty": lambda e: sp.pretty(e, use_unicode=False),
    "pretty unicode": lambda e: sp.pretty(e, use_unicode=True),
    "srepr": sp.srepr,
}


def printed(how, code):
    return PRINTERS[how](parse_expr(code, LOCALS, transformations=()))


if __name__ == "__main__":
    vectors = []
    for code in cases():
        v = vector("eval", [code], ev)
        if v["out"] == {"error": "RecursionError"}:
            continue
        vectors.append(v)
    for code in cases():
        if code.startswith("Array(") or code in ("T[i, 0, l]", "ArrayTensorProduct(U, U)"):
            vectors += [vector("print", [how, code], printed) for how in PRINTERS]
    write("arrayexpr", vectors, "sympy.tensor.array.expressions")
