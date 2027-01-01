"""Copy the solvers of SciPy that are plain Python, for the interpreter to run.

Run with the oracle Python, with numpy and scipy (see gen_diff_scipy_code.py):

    python oracle/gen_tables_scipy_sources.py

Writes crates/rsympy-core/src/parsing/scipy/copied/generated_*.py and
`mod.rs`, which says which file has which public name. What is C in
SciPy (MINPACK, LSODA, L-BFGS-B, SLSQP) is Rust in `crates/rsympy-scipy`. The
copies have no docstrings and none of the code for other array libraries; the
functions of SciPy's private modules that they call are in `shared.py`, which
is written by hand.
"""

import ast
import builtins
import importlib
import pathlib
import symtable
import sys

try:
    import scipy
except ImportError:
    if __name__ != "__main__":
        raise
    print("scipy is not here: the copies stay as they are")
    sys.exit(0)

assert scipy.__version__ == "1.18.1"
FROM = pathlib.Path(scipy.__file__).parent
OUT = pathlib.Path(__file__).resolve().parent.parent / "crates/rsympy-core/src/parsing/scipy/copied"

# file: (the module that has the names, the files of SciPy in it, and of some
# only these definitions or, after a minus, not these)
# (a group may use the ones above it)
GROUPS = {
    "util": ("scipy._lib._util", {
        "_lib/_util": "_RichResult _indenter _float_formatter_10 _dict_formatter _call_callback_maybe_halt",
    }),
    "hessians": ("scipy.optimize", {"optimize/_hessian_update_strategy": None}),
    "linesearch": ("scipy.optimize", {"optimize/_dcsrch": None, "optimize/_linesearch": "-line_search_BFGS"}),
    "numdiff": ("scipy.optimize", {
        "optimize/_numdiff": "-_sparse_difference _linear_operator_difference check_derivative group_columns",
    }),
    "functions": ("scipy.optimize", {
        "optimize/_differentiable_functions": None,
    }),
    "result": ("scipy.optimize", {
        "optimize/_optimize": "MemoizeJac _wrap_callback OptimizeResult OptimizeWarning _check_unknown_options "
        "_check_positive_definite is_finite_scalar _epsilon vecnorm _prepare_scalar_function _clip_x_for_func "
        "_check_clip_x _status_message _wrap_scalar_function _MaxFuncCallError "
        "_wrap_scalar_function_maxfun_validation _LineSearchError _line_search_wolfe12 "
        "_print_success_message_or_warn approx_fprime check_grad approx_fhess_p rosen rosen_der rosen_hess "
        "rosen_hess_prod",
        "optimize/_constraints": None,
    }),
    "scalar": ("scipy.optimize", {
        "optimize/_optimize": "fminbound _minimize_scalar_bounded Brent brent _minimize_scalar_brent golden "
        "_minimize_scalar_golden bracket BracketError _recover_from_bracket_error _endprint",
    }),
    "smooth": ("scipy.optimize", {
        "optimize/_optimize": "fmin_bfgs _minimize_bfgs fmin_cg _minimize_cg fmin_ncg _minimize_newtoncg",
    }),
    "simplex": ("scipy.optimize", {
        "optimize/_optimize": "fmin _minimize_neldermead _line_for_search _linesearch_powell fmin_powell "
        "_minimize_powell brute _Brute_Wrapper",
    }),
    "trust": ("scipy.optimize", {
        "optimize/_trustregion": None,
        "optimize/_trustregion_dogleg": None,
        "optimize/_trustregion_ncg": None,
    }),
    "lbfgsb": ("scipy.optimize", {"optimize/_lbfgsb_py": None}),
    "slsqp": ("scipy.optimize", {"optimize/_slsqp_py": None}),
    "minimize": ("scipy.optimize", {"optimize/_minimize": None}),
    "least_squares": ("scipy.optimize", {
        "optimize/_lsq/common": None,
        "optimize/_lsq/trf": None,
        "optimize/_lsq/dogbox": None,
        "optimize/_lsq/least_squares": None,
    }),
    "minpack": ("scipy.optimize", {"optimize/_minpack_py": None}),
    "zeros": ("scipy.optimize", {"optimize/_zeros_py": None}),
    "root": ("scipy.optimize", {"optimize/_spectral": None, "optimize/_root": "-_root_broyden1_doc _root_broyden2_doc _root_anderson_doc "
        "_root_linearmixing_doc _root_diagbroyden_doc _root_excitingmixing_doc _root_krylov_doc _root_nonlin_solve"}),
    "root_scalar": ("scipy.optimize", {"optimize/_root_scalar": "ROOT_SCALAR_METHODS MemoizeDer root_scalar"}),
    "ivp": ("scipy.integrate", {
        "integrate/_ivp/base": None,
        "integrate/_ivp/common": None,
        "integrate/_ivp/dop853_coefficients": None,
        "integrate/_ivp/rk": None,
        "integrate/_ivp/radau": None,
        "integrate/_ivp/bdf": None,
        "integrate/_ivp/lsoda": None,
        "integrate/_ivp/ivp": None,
    }),
    "odeint": ("scipy.integrate", {"integrate/_odepack_py": None}),
    "quadrature": ("scipy.integrate", {
        "integrate/_quadrature": "trapezoid tupleset cumulative_trapezoid _basic_simpson simpson "
        "_cumulatively_sum_simpson_integrals _cumulative_simpson_equal_intervals "
        "_cumulative_simpson_unequal_intervals _ensure_float_array cumulative_simpson romb",
    }),
    "quadpack": ("scipy.integrate", {
        "integrate/_quadpack_py": "dblquad tplquad nquad _RangeFunc _OptFunc _NQuad",
    }),
}

GROUPS["codata"] = ("scipy.constants", {
    "constants/_codata": "ConstantWarning _check_obsolete value unit precision find",
    "constants/_constants": "convert_temperature lambda2nu nu2lambda",
})

HEAD = """# Copied from SciPy {version} by oracle/gen_tables_scipy_sources.py. Do not edit.
# Copyright (c) 2001-2002 Enthought, Inc. 2003, SciPy Developers; the licence
# is in crates/rsympy-scipy/LICENSE-SCIPY.
# From: {modules}
import numpy as np
"""

# decorators that choose an array library or check the call for it
DECORATORS = ("xp_capabilities", "_deprecate", "wraps", "_transition_to_rng")
# (file, text, what is there instead)
CHANGES = [
    # the solver is an object, not numbers in an array
    ("lbfgsb", "_lbfgsb.setulb(", "solver.setulb("),
    ("lbfgsb", "    n_iterations = 0\n", "    n_iterations = 0\n    solver = _lbfgsb()\n"),
    ("linesearch", "line_search = line_search_wolfe1\n", "line_search = lambda *args, **kwargs: line_search_wolfe2(*args, **kwargs)\n"),
    ("root_scalar", "v = locals().get(k)", "v = {'xtol': xtol, 'rtol': rtol, 'maxiter': maxiter}[k]"),
    ("util", "    __setattr__ = dict.__setitem__\n    __delattr__ = dict.__delitem__\n",
     "\n    def __setattr__(self, name, value):\n        self[name] = value\n\n    def __delattr__(self, name):\n        del self[name]\n"),
    ("root_scalar", "methodc = getattr(optzeros,", "from scipy import optimize\n        methodc = getattr(optimize,"),
]
STANDARD = ("warnings", "math", "functools", "itertools", "collections", "inspect", "numpy", "sys", "operator", "copy")


class Clean(ast.NodeTransformer):
    def visit_FunctionDef(self, node):
        self.generic_visit(node)
        if isinstance(node, ast.FunctionDef):
            node.returns = None
        node.decorator_list = [d for d in node.decorator_list if not ast.unparse(d).startswith(DECORATORS)]
        if ast.get_docstring(node, clean=False) is not None:
            node.body = node.body[1:] or [ast.Pass()]
        if not node.body:
            node.body = [ast.Pass()]
        return node

    visit_ClassDef = visit_FunctionDef

    def visit_ImportFrom(self, node):
        # (their names are in the same file or in `shared.py`)
        there = not node.level and node.module.split(".")[0] in STANDARD
        return node if there and node.module not in ("numpy.typing", "collections.abc") else None

    def visit_Import(self, node):
        names = [a for a in node.names if a.name.split(".")[0] in STANDARD and a.name != "numpy"]
        return ast.Import(names) if names else None

    def visit_Call(self, node):
        # isinstance(x, a | b)
        self.generic_visit(node)
        if ast.unparse(node.func) == "isinstance" and isinstance(node.args[1], ast.BinOp):
            classes = [ast.parse(c, mode="eval").body for c in ast.unparse(node.args[1]).split(" | ")]
            node.args[1] = ast.Tuple(classes, ast.Load())
        return node

    def visit_arg(self, node):
        return ast.arg(node.arg)

    def visit_Attribute(self, node):
        self.generic_visit(node)
        if ast.unparse(node.value) in ("scipy.linalg", "linalg", "optzeros") and "np." not in ast.unparse(node):
            return ast.Name(node.attr, node.ctx)
        if ast.unparse(node.value) == "dop853_coefficients":
            return ast.Name(f"_dop853_{node.attr}", node.ctx)
        return node

    def visit_Assign(self, node):
        # (`__class_getitem__ = classmethod(GenericAlias)`)
        return None if "GenericAlias" in ast.unparse(node) else self.generic_visit(node)

    def visit_AnnAssign(self, node):
        self.generic_visit(node)
        if "GenericAlias" in ast.unparse(node):
            return None
        return ast.copy_location(ast.Assign([node.target], node.value), node) if node.value else None


class Renamed(ast.NodeTransformer):
    def __init__(self, names):
        self.names = names

    def visit_Name(self, node):
        return ast.Name(self.names.get(node.id, node.id), node.ctx)


def targets(node):
    if isinstance(node, (ast.FunctionDef, ast.ClassDef)):
        return {node.name}
    if isinstance(node, ast.AnnAssign):
        return {node.target.id}
    if isinstance(node, ast.Assign):
        return {n.id for t in node.targets for n in ast.walk(t) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)}
    return set()


def split(node):
    """One import statement for each name, by the name it gives."""
    for a in node.names:
        one = ast.Import([a]) if isinstance(node, ast.Import) else ast.ImportFrom(node.module, [a], 0)
        yield a.asname or a.name.split(".")[0], one


def definitions(module, only):
    tree = Clean().visit(ast.parse((FROM / f"{module}.py").read_text()))
    body = [n for n in tree.body if not (isinstance(n, ast.Expr) and isinstance(n.value, ast.Constant))]
    if module.endswith("dop853_coefficients"):
        names = {t: f"_dop853_{t}" for n in body for t in targets(n)}
        body = [Renamed(names).visit(n) for n in body]
    if module.endswith(("radau", "bdf")):
        names = {t: f"_{module.split('/')[-1]}_{t}" for n in body for t in targets(n) if t.isupper()}
        body = [Renamed(names).visit(n) for n in body]
    body = [n for n in body if not targets(n) & {"__all__", "__docformat__"}]
    imports = [one for n in body if isinstance(n, (ast.Import, ast.ImportFrom)) for one in split(n)]
    body = [n for n in body if not isinstance(n, (ast.Import, ast.ImportFrom))]
    if only and only.startswith("-"):
        body = [n for n in body if not targets(n) & set(only[1:].split())]
    elif only:
        body = [n for n in body if targets(n) & set(only.split())]
    return imports, body


def unknown(text):
    """The names that the file uses and does not define."""
    top = symtable.symtable(text, "copy", "exec")
    here = {s.get_name() for s in top.get_symbols() if s.is_assigned() or s.is_imported() or s.is_namespace()}
    used = set()
    todo = [top]
    while todo:
        table = todo.pop()
        todo += table.get_children()
        used |= {s.get_name() for s in table.get_symbols() if s.is_referenced() and (s.is_global() or table is top)}
    return sorted(used - here - set(dir(builtins)))


def codata():
    """The measured constants of nature as they are when SciPy has read its
    tables, and its functions for them."""
    from scipy.constants import _codata as c
    rows = [f"    {k!r}: {v!r}," for k, v in c.physical_constants.items()]
    return "\n".join([
        "import warnings",
        "physical_constants = {", *rows, "}",
        "_current_constants = {k: physical_constants[k] for k in (", *(f"    {k!r}," for k in c._current_constants), ")}",
        f"_current_codata = {c._current_codata!r}",
        "_obsolete_constants = {k: True for k in physical_constants if k not in _current_constants}",
        "for k in (", *(f"    {k!r}," for k in c._aliases if k in c._obsolete_constants), "):",
        "    del _obsolete_constants[k]",
        "c = 299792458.0",
        "zero_Celsius = 273.15",
        "",
    ])


def constants():
    """The other names of `scipy.constants`: `name value`."""
    import scipy.constants as c
    there = {n: getattr(c, n) for n in c.__all__}
    lines = [f"{n} {v!r}" for n, v in sorted(there.items()) if type(v) in (int, float)]
    (OUT / "generated_constants.txt").write_text("\n".join(lines) + "\n")


def main():
    constants()
    OUT.mkdir(exist_ok=True)
    shared = (OUT / "shared.py").read_text()
    there = {t for n in ast.parse(shared).body for t in targets(n)}
    there |= {a.asname or a.name for n in ast.parse(shared).body if isinstance(n, (ast.Import, ast.ImportFrom)) for a in n.names}
    where = dict.fromkeys(there, "shared")
    rows = []
    for group, (home, modules) in GROUPS.items():
        nodes, imports = [], {}
        for m, only in modules.items():
            its_imports, its_nodes = definitions(m, only)
            imports |= {name: ast.unparse(n) for name, n in its_imports}
            nodes += its_nodes
        body = "\n\n\n".join(ast.unparse(n) for n in nodes) + "\n"
        if group == "codata":
            body = codata() + "\n\n" + body.replace(" and key not in _aliases", "")
        for of, there_now, instead in CHANGES:
            if of == group:
                assert body.count(there_now) == 1, there_now
                body = body.replace(there_now, instead)
        used = set(unknown(body))
        lines = sorted({line for name, line in imports.items() if name in used})
        head = HEAD.format(version=scipy.__version__, modules=", ".join(modules)) + "\n".join(lines) + "\n"
        needs = unknown(head + body)
        missing = [n for n in needs if n not in where]
        if missing:
            print(group, "misses", *missing)
        for other in ("shared", *GROUPS):
            if names := [n for n in needs if where.get(n) == other]:
                head += f"from scipy._copied.{other} import {', '.join(names)}\n"
        for n in nodes:
            where |= dict.fromkeys(targets(n), group)
        (OUT / f"generated_{group}.py").write_text(head + "\n\n" + body)
        public = __import__(home, fromlist=["x"])
        nodes += ast.parse("physical_constants = {}").body if group == "codata" else []
        names = sorted(t for n in nodes for t in targets(n) if hasattr(public, t) and t in getattr(public, "__all__", ()))
        for t in sorted({t for i, n in enumerate(nodes) for t in targets(n) if any(t in targets(o) for o in nodes[:i])}):
            print(f"{t} is there twice in {group}")
        for t in names:
            its = [getattr(importlib.import_module("scipy." + m.replace("/", ".")), t, None) for m in modules]
            # (`line_search` is a function of the copy: see CHANGES)
            if t != "line_search" and not any(i is getattr(public, t) for i in its):
                print(f"{home}.{t} is something else")
        rows.append((group, home, names or [""]))
    out = [
        "//! Generated by oracle/gen_tables_scipy_sources.py. Do not edit.",
        "",
        "/// What the copies call that is not copied.",
        'pub static SHARED: &str = include_str!("shared.py");',
        "",
        "/// The name of a copied file, the module that has its names, the source,",
        "/// and the names that are public.",
        "#[rustfmt::skip]",
        "pub type Source = (&'static str, &'static str, &'static str, &'static [&'static str]);",
        "",
        "#[rustfmt::skip]",
        "pub static SOURCES: &[Source] = &[",
    ]
    for group, home, names in rows:
        out.append(f'    (\n        "{group}",\n        "{home}",\n        include_str!("generated_{group}.py"),\n        &[')
        out += [f'            "{m}",' for m in names]
        out.append("        ],\n    ),")
    out.append("];")
    (OUT / "mod.rs").write_text("\n".join(out) + "\n")


if __name__ == "__main__":
    main()
