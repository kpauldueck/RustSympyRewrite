"""Copy the functions of NumPy for polynomials and slopes, which are plain
Python, for the interpreter to run.

Run with a Python that has numpy and scipy, or nothing is written:

    python oracle/gen_tables_numpy_sources.py

Writes crates/rsympy-core/src/parsing/numpy/generated_copied.py.
"""

import ast
import pathlib
import sys

try:
    import numpy
    import gen_tables_scipy_sources as copy
except ImportError:
    print("numpy or scipy is not here: the copies stay as they are")
    sys.exit(0)

assert numpy.__version__ == "2.5.5"
OUT = pathlib.Path(__file__).resolve().parent.parent / "crates/rsympy-core/src/parsing/numpy/generated_copied.py"
FILES = {
    "_polynomial_impl": "-_raise_power",
    "_function_base_impl": "gradient trim_zeros _arg_trim_zeros interp _weights_are_valid average cov corrcoef diff",
    "_twodim_base_impl": "vander",
    "_type_check_impl": "mintypecode _typecodes_by_elsize",
}
HEAD = '''# Copied from NumPy {version} by oracle/gen_tables_numpy_sources.py. Do not edit.
# Copyright (c) 2005-2025, NumPy Developers; the licence is in
# crates/rsympy-numpy/LICENSE-NUMPY.
import functools
import operator
import re
import warnings
import numpy as np
from numpy._written import _to_real_if_imag_zero, compiled_interp, compiled_interp_complex, normalize_axis_index, normalize_axis_tuple
from numpy import (
    {names},
)
from numpy.exceptions import RankWarning
from numpy.linalg import eigvals, inv, lstsq
'''


class Plain(ast.NodeTransformer):
    """`np` for all the names of numpy's private modules."""

    def visit_Name(self, node):
        return ast.Name("np", node.ctx) if node.id in ("NX", "_nx") else node

    def visit_Attribute(self, node):
        if ast.unparse(node) == "_nx.normalize_axis_tuple":
            return ast.Name("normalize_axis_tuple", node.ctx)
        return self.generic_visit(node)


def main():
    copy.FROM = pathlib.Path(numpy.__file__).parent / "lib"
    copy.DECORATORS = ("array_function_dispatch", "set_module", "finalize_array_function_like")
    nodes = []
    for file, only in FILES.items():
        only = None if only == "-_raise_power" else only
        nodes += copy.definitions(file, only)[1]
    nodes = [n for n in nodes if not any(t.endswith("_dispatcher") or t == "array_function_dispatch" for t in copy.targets(n))]
    body = "\n\n\n".join(ast.unparse(Plain().visit(n)) for n in nodes) + "\n"
    body = body.replace("from numpy.linalg._linalg import _to_real_if_imag_zero", "pass")
    body = body.replace("p.__truediv__(np.arange(len(p), 0, -1))", "p / np.arange(len(p), 0, -1)")
    body = body.replace("np._NoValue", "None").replace("skip_file_prefixes=(os.path.dirname(__file__),)", "stacklevel=2")
    body = body.replace("multiply.accumulate(tmp[:, 1:], out=tmp[:, 1:], axis=1)", "tmp[:, 1:] = multiply.accumulate(tmp[:, 1:], axis=1)")
    head = HEAD.format(version=numpy.__version__, names="numpy")
    names = copy.unknown(head + "\n" + body)
    missing = [n for n in names if not hasattr(numpy, n)]
    if missing:
        print("misses", *missing)
    OUT.write_text(HEAD.format(version=numpy.__version__, names=",\n    ".join(names)) + "\n\n" + body)


if __name__ == "__main__":
    main()
