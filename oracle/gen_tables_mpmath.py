"""Copy the parts of mpmath that are plain Python, for the interpreter to run.

Run with the oracle Python (see gen_core_tables.py):

    python oracle/gen_tables_mpmath.py

Writes crates/rsympy-core/src/parsing/pyrun/mpmath/generated_*.py and
`generated.rs`, which says which file has which method of mpmath's context `mp`. The numbers, the
special functions and the products of matrices are written in Rust
(`crates/rsympy-mpf`, `parsing/lambdify/mp.rs`); this is what mpmath builds of
them: root finding, numeric derivatives, sums, differential equations, linear
algebra. The copies have no docstrings, and the few changes are below.
"""

import ast
import pathlib

import mpmath

assert mpmath.__version__ == "1.3.0"
FROM = pathlib.Path(mpmath.__file__).parent
OUT = pathlib.Path(__file__).resolve().parent.parent / "crates/rsympy-core/src/parsing/pyrun/mpmath"

# file: the modules of mpmath in it, and of some modules only these functions
GROUPS = {
    "base": {
        "ctx_base": "nprint chop almosteq arange linspace "
        "sum_accurately mul_accurately maxcalls memoize _re _im bad_domain warn",
        "ctx_mp": "fprod absmin absmax _is_real_type _is_complex_type",
        "matrices/matrices": "eye diag zeros ones hilbert randmatrix swap_row extend norm mnorm",
    },
    "sums": {"calculus/extrapolation": None},
    "roots": {"calculus/optimization": None, "calculus/polynomials": None},
    "derivatives": {
        "calculus/differentiation": None,
        "calculus/odes": None,
        "calculus/approximation": None,
    },
    "laplace": {"calculus/inverselaplace": None},
    "quadrature": {"calculus/quadrature": None},
    "identification": {"identification": None},
    "linalg": {"matrices/linalg": None},
    "matrix_functions": {"matrices/calculus": None},
    "eigen": {"matrices/eigen": None},
    "eigen_symmetric": {"matrices/eigen_symmetric": None},
}

HEAD = """# Copied from mpmath 1.3.0 by oracle/gen_tables_mpmath.py. Do not edit.
# Copyright (c) 2005-2021 Fredrik Johansson and mpmath contributors;
# the licence is in licenses/MPMATH.
# From: {modules}
"""

# what the copies take from elsewhere
NEEDS = {
    "xrange": "xrange = range",
    "izip": "izip = zip",
    "iteritems": "def iteritems(d):\n    return d.items()",
    "int_types": "int_types = (int,)",
    "sqrt_fixed": "def sqrt_fixed(x, prec):\n    return isqrt(x << prec)",
    "isqrt": "from math import isqrt",
    "math": "import math",
    "re": "import re",
    "copy": "from copy import copy",
    "bisect": "from bisect import bisect",
    "gt": "from operator import gt, lt",
    "rule_of": "_rules = {}\n\n\ndef rule_of(ctx, cls):\n"
    "    if cls not in _rules:\n        _rules[cls] = cls(ctx)\n    return _rules[cls]",
}

# attributes of the context that keep an object of the module
RULES = {
    "_tanh_sinh": "TanhSinh",
    "_gauss_legendre": "GaussLegendre",
    "_fixed_talbot": "FixedTalbot",
    "_stehfest": "Stehfest",
    "_de_hoog": "deHoog",
    "_cohen": "Cohen",
}


class Clean(ast.NodeTransformer):
    def visit_FunctionDef(self, node):
        self.generic_visit(node)
        node.decorator_list = [d for d in node.decorator_list if ast.unparse(d) != "defun"]
        if ast.get_docstring(node, clean=False) is not None:
            node.body = node.body[1:] or [ast.Pass()]
        return node

    visit_ClassDef = visit_FunctionDef

    def visit_Assign(self, node):
        # (the functions of mpmath have no texts here)
        return None if ast.unparse(node.targets[0]).endswith(".__doc__") else self.generic_visit(node)

    def visit_Attribute(self, node):
        self.generic_visit(node)
        if node.attr in RULES and ast.unparse(node.value) == "ctx" and isinstance(node.ctx, ast.Load):
            return ast.parse(f"rule_of(ctx, {RULES[node.attr]})", mode="eval").body
        return node


def definitions(module, only):
    """The functions and classes, and the tables beside them."""
    out = []
    tree = Clean().visit(ast.parse((FROM / f"{module}.py").read_text()))
    for node in tree.body:
        if isinstance(node, ast.ClassDef) and (
            node.name.endswith(("Methods", "Context")) or node.name in ("Eigen",)
        ):
            out += [m for m in node.body if isinstance(m, ast.FunctionDef) and m.name != "__init__"]
        elif isinstance(node, (ast.FunctionDef, ast.ClassDef)) and node.name != "defun":
            out.append(node)
        elif isinstance(node, ast.Assign) and only is None and isinstance(node.targets[0], ast.Name):
            out.append(node)
    # (`dir(ctx)` has names that the interpreter does not know)
    if module == "identification":
        find = ast.parse(
            "namespace = {n: getattr(ctx, n) for p in constants for n in re.findall('[a-zA-Z_][a-zA-Z0-9_]*', p)"
            " if hasattr(ctx, n)}"
        ).body[0]
        places = [b for n in ast.walk(tree) for b in [getattr(n, "body", None), getattr(n, "orelse", None)]
                  if isinstance(b, list)]
        done = [b.__setitem__(i, find) for b in places for i, s in enumerate(b)
                if ast.unparse(s).startswith("namespace = ")]
        assert len(done) == 1
    if only is not None:
        only = only.split()
        found = {n.name: n for n in out if isinstance(n, ast.FunctionDef)}
        out = [found[n] for n in only]
    return out


def main():
    OUT.mkdir(exist_ok=True)
    rows = []
    for group, modules in GROUPS.items():
        nodes = [n for m, only in modules.items() for n in definitions(m, only)]
        body = "\n\n\n".join(ast.unparse(n) for n in nodes)
        used = {n.id for n in ast.walk(ast.parse(body)) if isinstance(n, ast.Name)}
        defined = {getattr(n, "name", None) for n in nodes}
        used |= {"isqrt"} if "sqrt_fixed" in used else set()
        needs = [NEEDS[k] for k in reversed(NEEDS) if k in used and k not in defined]
        needs = [n for n in needs if "import" in n] + [n for n in needs if "import" not in n]
        text = HEAD.format(modules=", ".join(modules)) + "\n".join(needs) + "\n\n\n" + body + "\n"
        (OUT / f"generated_{group}.py").write_text(text)
        methods = sorted(
            n.name for n in nodes
            if isinstance(n, ast.FunctionDef) and n.args.args and n.args.args[0].arg == "ctx"
            and hasattr(mpmath.mp, n.name)
        )
        rows.append((group, methods))
    out = [
        "//! Generated by oracle/gen_tables_mpmath.py. Do not edit.",
        "",
        "/// The copied files, and the methods of `mpmath.mp` that each has.",
        "#[rustfmt::skip]",
        "pub static SOURCES: &[(&str, &[&str])] = &[",
    ]
    for group, methods in rows:
        out.append(f'    (\n        include_str!("generated_{group}.py"),\n        &[')
        out += [f'            "{m}",' for m in methods]
        out.append("        ],\n    ),")
    out.append("];")
    (OUT / "generated.rs").write_text("\n".join(out) + "\n")
    print({g: len(m) for g, m in rows})


if __name__ == "__main__":
    main()
