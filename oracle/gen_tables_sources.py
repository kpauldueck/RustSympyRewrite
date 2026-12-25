"""Copy small helpers of SymPy that only use Python, for the interpreter to run.

Run with the oracle Python (see gen_core_tables.py):

    python oracle/gen_tables_sources.py

Writes crates/rsympy-core/src/parsing/pyrun/generated_sources.py. What SymPy's
own functions need of these is written in Rust (a word is reduced by
`combinatorics/rewriting.rs`, not by `RewritingSystem`); this is for the code
that asks for the helper itself. After a line `#: sympy.core.containers` come
the names that the helpers of this module take from elsewhere, and the helpers
without their docstrings and annotations.
"""

import ast
import builtins
import importlib
import inspect
import pathlib
import types

OUT = pathlib.Path(__file__).resolve().parent.parent / "crates/rsympy-core/src/parsing/pyrun/generated_sources.py"

HELPERS = {
    "sympy.assumptions.lra_satask": "WHITE_LIST check_satisfiability get_all_pred_and_expr_from_enc_cnf",
    "sympy.assumptions.satask": "check_satisfiability",
    "sympy.assumptions.handlers.common": "AskHandler CommonHandler ask_all ask_any",
    "sympy.assumptions.handlers.matrices": "BM_elements MS_elements",
    "sympy.combinatorics.fp_groups": "xfp_group",
    "sympy.combinatorics.rewritingsystem": "RewritingSystem",
    "sympy.combinatorics.rewritingsystem_fsm": "State StateMachine",
    "sympy.core.assumptions": "StdFactKB as_property",
    "sympy.core.containers": "OrderedSet",
    "sympy.core.expr": "ExprBuilder",
    "sympy.core.facts": "FactKB InconsistentAssumptions Prover TautologyDetected",
    "sympy.core.kind": "KindDispatcher",
    "sympy.core.mul": "NC_Marker",
    "sympy.core.multidimensional": "apply_on_element",
    "sympy.crypto.crypto": "NonInvertibleCipherWarning",
    "sympy.holonomic.holonomic": "DMFdiff DMFsubs",
    "sympy.integrals.heurisch": "BesselTable DiffCache",
    "sympy.integrals.laplace": "DEBUG_WRAP",
    "sympy.logic.algorithms.lra_theory": "ALLOWED_PRED Boundary HANDLE_NEGATION LRARational LRASolver LRAVariable",
    "sympy.matrices.expressions.slice": "mat_slice_of_slice normalize slice_of_slice",
    "sympy.multipledispatch.conflict": "edge",
    "sympy.multipledispatch.core": "ismethod",
    "sympy.parsing.sympy_parser": "AppliedFunction ParenthesisGroup",
    "sympy.polys.compatibility": "IPolys",
    "sympy.polys.densebasic": "dmp_slice dmp_slice_in",
    "sympy.polys.domains.realfield": "to_rational",
    "sympy.polys.euclidtools": "_collins_crt",
    "sympy.polys.factortools": "dmp_zz_wang_lead_coeffs dmp_zz_wang_test_points",
    "sympy.polys.groebnertools": "sig_key",
    "sympy.polys.matrices.linsolve": "sympy_dict_to_dm",
    "sympy.polys.matrices.normalforms": "add_columns",
    "sympy.polys.matrices.sdm": "binop_dict sdm_dotvec sdm_matmul sdm_matvecmul sdm_matmul_exraw sdm_nullspace_from_rref"
                                " sdm_particular_from_rref sdm_transpose unop_dict",
    "sympy.polys.monomials": "monomial_pow term_div",
    "sympy.polys.numberfields.galoisgroups": "has_square_disc",
    "sympy.polys.polyquinticconst": "PolyQuintic",
    "sympy.polys.polyutils": "expr_from_dict",
    "sympy.polys.rootisolation": "dup_outer_refine_real_root",
    "sympy.polys.numberfields.galois_resolvents": "Resolvent s_vars wrap",
    "sympy.polys.subresultants_qq_zz": "create_ma final_touches find_degree row2poly",
    "sympy.series.gruntz": "SubsSet build_expression_tree",
    "sympy.sets.sets": "is_function_invertible_in_set set_function",
    "sympy.simplify.cse_main": "FuncArgTracker",
    "sympy.solvers.ode.riccati": "compute_m_ybar",
    "sympy.utilities.matchpy_connector": "ReplacementInfo",
}

# The only methods taken from a large class.
METHODS = {"IPolys": lambda name: name.startswith("gf_") or name in ("to_gf_dense", "from_gf_dense")}


class Bare(ast.NodeTransformer):
    """Takes out docstrings and annotations."""

    def body(self, node):
        self.generic_visit(node)
        # (`public` only adds to `__all__`)
        node.decorator_list = [d for d in node.decorator_list if ast.unparse(d) != "public"]
        if ast.get_docstring(node) is not None:
            node.body = node.body[1:] or [ast.Pass()]
        return node

    def visit_ClassDef(self, node):
        if keep := METHODS.get(node.name):
            node.decorator_list = []
            node.body = [n for n in node.body if isinstance(n, ast.FunctionDef) and keep(n.name)]
        # (`list[TOKEN]`)
        node.bases = [b.value if isinstance(b, ast.Subscript) else b for b in node.bases]
        if any(ast.unparse(b) == "NamedTuple" for b in node.bases):
            fields = " ".join(n.target.id for n in node.body if isinstance(n, ast.AnnAssign))
            return ast.parse(f"{node.name} = namedtuple({node.name!r}, {fields!r})").body[0]
        return self.body(node)

    def visit_FunctionDef(self, node):
        node.returns = None
        return self.body(node)

    def visit_arg(self, node):
        node.annotation = None
        return node

    def visit_AnnAssign(self, node):
        return ast.Assign([node.target], node.value) if node.value else None


def imported(module, name):
    """The line that gives `name` in the module."""
    o = vars(module)[name]
    if isinstance(o, types.ModuleType):
        return f"import {o.__name__} as {name}"
    home = getattr(o, "__module__", None) or ""
    if home.startswith("mpmath."):
        home = "mpmath"
    if isinstance(o, (type, types.FunctionType)) and home != module.__name__ and "." not in o.__qualname__ \
            and getattr(importlib.import_module(home), o.__name__, None) is o:
        return f"from {home} import {o.__name__} as {name}"
    return f"from {module.__name__} import {name}"


def section(path, names):
    module = importlib.import_module(path)
    tree = ast.parse(inspect.getsource(module))
    found = [Bare().visit(n) for n in tree.body
             if getattr(n, "name", None) in names or isinstance(n, ast.Assign) and ast.unparse(n.targets[0]) in names]
    assert len(found) == len(names), (path, names)
    used = {n.id for f in found for n in ast.walk(f) if isinstance(n, ast.Name)}
    lines = [imported(module, n) for n in sorted(used - set(names)) if n in vars(module) and not hasattr(builtins, n)]
    if "namedtuple" in used and "namedtuple" not in vars(module):
        lines.append("from collections import namedtuple")
    return "\n".join([f"#: {path}", *lines, *(ast.unparse(ast.fix_missing_locations(f)) for f in found)])


if __name__ == "__main__":
    OUT.write_text("".join(section(p, n.split()) + "\n" for p, n in sorted(HELPERS.items())))
