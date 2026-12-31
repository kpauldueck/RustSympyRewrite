"""Differential vectors for sympy.liealgebras.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_liealgebras.py

Writes oracle/diff/core_liealgebras.json, replayed by
crates/rsympy-core/tests/diff_liealgebras.rs: every method of every series
at small ranks, with the arguments that SymPy does not check. Matrices are
written as lists of rows, and an mpf as its `_mpf_`.
"""

from sympy.liealgebras.cartan_type import CartanType
from sympy.liealgebras.root_system import RootSystem
from sympy.liealgebras.weyl_group import WeylGroup
from sympy.matrices import MatrixBase

from exprenc import vector, write

RANKS = {"A": range(1, 6), "B": range(2, 6), "C": range(3, 6),
         "D": range(3, 6), "E": range(6, 9), "F": [4], "G": [2]}
ELEMENTS = ["", "r1", "r2", "r1*r1", "r1*r2", "r2*r1*r2", "r1*r2*r1*r2",
            "r1*r1*r2*r2", "r1*r2*r2*r1", "r1*r2*r2*r2*r1", "r2*r2*r1",
            "r1*r2*r1*r2*r1*r2", "r2*r3", "r2*r3*r4", "r3*r4", "r3*r2*r5", "r0",
            "r9", "r2*r10", "r2 * r3", "xyz"]


def plain(v):
    if isinstance(v, MatrixBase):
        return v.tolist()
    return list(v._mpf_) if hasattr(v, "_mpf_") else v


def call(kind, name, method, *args):
    obj = {"type": CartanType, "roots": RootSystem, "weyl": WeylGroup}[kind](name)
    return plain(getattr(obj, method)(*args))


def new(name):
    t = CartanType(name)
    return None if t is None else [t.series, t.n]


def vectors():
    out = [vector("new", [name], new) for name in
           ["A3", "A0", "A-1", "B1", "B2", "C2", "D2", "E5", "E9", "F3", "G3", "H3",
            "", "A", "Ax", "A 3", "a3", "B+3", "C1_0", "D1__0", "3A"]]

    def add(kind, name, method, *args):
        out.append(vector("call", [kind, name, method, *args], call))

    for series, ranks in RANKS.items():
        for n in ranks:
            name = f"{series}{n}"
            for m in ("rank", "dimension", "roots", "basis", "positive_roots",
                      "cartan_matrix", "dynkin_diagram", "highest_root",
                      "lie_algebra"):
                add("type", name, m)
            for i in range(-1, n + 3):
                add("type", name, "simple_root", i)
            for i, j in [(0, 1), (1, 0), (-1, 0), (1, 1), (0, 9)]:
                add("type", name, "basic_root", i, j)
            for m in ("simple_roots", "all_roots", "root_space", "cartan_matrix",
                      "dynkin_diagram"):
                add("roots", name, m)
            roots = RootSystem(name).simple_roots()
            for i, j in [(1, 2), (1, 1), (n, 1), (0, 1), (-1, 1), (n + 1, 1)]:
                add("roots", name, "add_simple_roots", i, j)
                if i in roots and j in roots:
                    add("roots", name, "add_as_roots", roots[i], roots[j])
            for m in ("generators", "group_order", "group_name", "coxeter_diagram"):
                add("weyl", name, m)
            for w in ELEMENTS:
                add("weyl", name, "matrix_form", w)
                # (r1 of type E has no order: SymPy's loop does not end)
                if series != "E" or "1" not in w:
                    add("weyl", name, "element_order", w)
    return out


if __name__ == "__main__":
    write("liealgebras", vectors(), __doc__.split("\n\n")[0])
