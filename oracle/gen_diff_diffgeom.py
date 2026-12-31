"""Differential vectors for `sympy.diffgeom`, where SymPy's own tests leave branches uncovered.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_diffgeom.py

Writes oracle/diff/core_diffgeom.json, replayed by
crates/rsympy-core/tests/diff_diffgeom.rs. Its one op, `eval`, runs code with
`from sympy import *`, `from sympy.diffgeom import *`, the objects of
`sympy.diffgeom.rn` and the names of `locals_()`, and gives (`sstr`, `srepr`, `latex`), with
the coordinate systems of `SYSTEMS` in the `srepr` written by name and no dummy indices.
"""

import re
import warnings

import sympy as sp
from sympy import Function, Symbol, symbols
from sympy.diffgeom import diffgeom, rn

from exprenc import fresh_state, write

SYSTEMS = ["R2_r", "R2_p", "R3_r", "R3_c", "R3_s", "cs", "other"]
CLASSES = [
    "Manifold", "Patch", "CoordSystem", "BaseScalarField", "BaseVectorField", "Commutator", "Differential",
    "TensorProduct", "WedgeProduct", "LieDerivative", "BaseCovarDerivativeOp", "CovarDerivativeOp",
]
FUNCTIONS = ["contravariant_order", "covariant_order", "vectors_in_basis", "twoform_to_matrix", "metric_to_Christoffel_1st",
             "metric_to_Christoffel_2nd", "metric_to_Riemann_components", "metric_to_Ricci_components"]


def locals_():
    """The names the codes use, made anew for each (diff_diffgeom.rs has its own copy)."""
    d = {n: getattr(rn, n) for n in rn.__all__ if n[-1] in "rpcs2" and n[:2] in ("R2", "R3") or n == "R3"}
    d["R2_origin"] = rn.R2_origin
    d.update({n: getattr(diffgeom, n) for n in CLASSES + FUNCTIONS})
    x, y = symbols("x y")
    p = Symbol("p", positive=True)
    m = diffgeom.Manifold("m", 2)
    patch = diffgeom.Patch("P_1", m)
    d.update(x=x, y=y, p=p, f=Function("f"), g=Function("g"), m=m, patch=patch,
             cs=diffgeom.CoordSystem("cs", patch, [x, p]), other=diffgeom.CoordSystem("other_a", patch))
    return d


SCALARS = [
    "R2.x", "R2.r", "R2.theta", "R2.x*R2.y", "R2.x**2 + R2.r", "f(R2.x)", "f(R2.x*R2.y)", "f(R2.r, R2.theta)",
    "sin(R2.theta)*R2.r", "x*R2.x + y", "Integer(3)", "R2.x/R2.y", "exp(R2.x)*g(R2.y)", "R2.r**x", "atan2(R2.y, R2.x)",
    "log(R2.r) - R2.theta**2", "cs.base_scalar(0)*x + cs.base_scalar(1)",
]
VECTORS = [
    "R2.e_x", "R2.e_y", "R2.e_r", "R2.e_theta", "R2.x*R2.e_y - R2.y*R2.e_x", "R2.e_x + R2.e_r", "f(R2.x, R2.y)*R2.e_x",
    "x*R2.e_theta", "R2.r*R2.e_r + R2.e_theta/R2.r",
]
METRICS = [
    "TensorProduct(R2.dx, R2.dx) + TensorProduct(R2.dy, R2.dy)", "R2.x*TensorProduct(R2.dx, R2.dx) + TensorProduct(R2.dy, R2.dy)",
    "f(R2.x)*TensorProduct(R2.dx, R2.dx) + R2.y**2*TensorProduct(R2.dy, R2.dy)", "TensorProduct(R2.dx, R2.dy)", "R2.dx", "R2.x",
    "TensorProduct(R2.dx, R2.dr) + TensorProduct(R2.dr, R2.dx)", "TensorProduct(R2.dx, R2.dx) + R2.dx",
    "TensorProduct(R2.dr, R2.dr) + R2.r**2*TensorProduct(R2.dtheta, R2.dtheta)", "TensorProduct(R2.e_x, R2.dx)",
]
CONNECTIONS = [
    "[[[R2.x, 0], [1, 2]], [[R2.y, x], [f(R2.x), 0]]]", "metric_to_Christoffel_2nd(TensorProduct(R2.dx, R2.dx) + TensorProduct(R2.dy, R2.dy))",
    "((1, 2), (3, 4))",
]
FORMS = [
    "R2.dx", "R2.dy", "R2.dr", "R2.dtheta", "R2.x*R2.dy", "R2.dx + R2.x*R2.dy", "Differential(f(R2.x, R2.y))",
    "Differential(R2.x*R2.dy)", "Differential(R2.x*R2.y)", "Differential(f(R2.r)*R2.dtheta)", "f(R2.x)*R2.dr",
    "TensorProduct(R2.dx, R2.dy)", "TensorProduct(R2.dx, R2.dx) + 2*TensorProduct(R2.dy, R2.dx)",
    "WedgeProduct(R2.dx, R2.dy)", "WedgeProduct(R2.dx, R2.dy, R2.dr)", "WedgeProduct(TensorProduct(R2.dx, R2.dy), R2.dr)",
    "TensorProduct(R2.x, R2.dx, 3, R2.dy)", "TensorProduct(R2.e_x, R2.dy)", "TensorProduct(R2.e_x, R2.e_y)",
    "TensorProduct(R2.x, x)", "TensorProduct(R2.x, R2.dx)", "TensorProduct()", "WedgeProduct(R2.x, R2.dx)",
    "LieDerivative(R2.e_x, R2.dx)", "LieDerivative(R2.e_x, R2.x*R2.dy)", "LieDerivative(R2.e_r, TensorProduct(R2.dx, R2.dy))",
    "WedgeProduct(R3_r.dx, R3_r.dy)", "Differential(WedgeProduct(R2.x*R2.dx, R2.dy))",
]
CODES = [
    "R2", "R3", "R2_origin", "R2_r", "R2_p", "R3_s", "cs", "other", "patch", "m", "R2.dim", "R2_origin.dim", "R2_r.dim",
    "R2_r.symbols[0]", "R2_p.symbols[0]", "cs.symbols", "other.symbols", "cs.name", "cs.patch", "cs.manifold", "cs.relations",
    "R2_r.relations", "R2_r.base_scalars()", "R2_p.base_vectors()", "R3_c.base_oneforms()", "R3_s.coord_functions()",
    "cs.base_scalar(5)", "cs.base_vector(x)", "cs.base_oneform(1)", "cs.base_scalar(-1)", "cs.base_scalar(1.5)", "R2_r.x", "R2_p.e_r", "R2_p.dr",
    "R3_c.psi", "R3_s.dphi", "R3_r.e_z", "R2.e_theta", "R2_origin.dtheta", "R2.x.coord_sys", "R2.x.index", "R2.x.patch", "R2.e_r.manifold",
    "R2.e_r.dim", "R2.x.free_symbols == set()", "R2.x.is_commutative", "R2.e_x.is_commutative", "R2.dx.is_commutative",
    "TensorProduct(R2.dx, R2.dy).is_commutative", "R2.x*R2.y == R2.y*R2.x", "R2.e_x*R2.x", "R2.dx*R2.dy", "R2.dy*R2.dx",
    "Manifold('M^2_a', 2)", "Manifold('M', x)", "Manifold(2, 2)", "Patch('P', m)", "Patch(2, m)", "CoordSystem('c', patch)",
    "CoordSystem('c', patch, [x, p])", "CoordSystem('c', patch, [x, 2, y])", "CoordSystem('c', patch, ['a', 'b'])",
    "CoordSystem('c', patch, names=['a', 'b'])", "CoordSystem('c', patch, (x, y), {('c', 'd'): [(x, y), (x + y, x - y)]})",
    "CoordSystem('c', patch, (x, y), {('c', 'd'): Lambda((x, y), (x + y, x - y))})",
    "CoordSystem('c', patch, (x, y)) == CoordSystem('c', patch, (x, y), {})", "Manifold('m', 2) == m", "Manifold('m', 3) == m",
    "cs.symbols[0] == x", "cs.symbols[0] == CoordSystem('d', patch, [x, p]).symbols[0]",
    "Commutator(R2.e_x, R2.e_x)", "Commutator(R2.e_x, R2.x)", "Commutator(R2.dx, R2.e_x)", "Commutator(R2.e_x, 2)",
    "Differential(R2.e_x)", "Differential(R2.dx)", "Differential(x)", "Differential(3)", "Commutator(R2.x*R2.e_x, cs.base_vector(0))",
    "LieDerivative(R2.dx, R2.x)", "LieDerivative(R2.e_x, R2.e_y*R2.x)", "LieDerivative(R2.x, R2.dx)",
    "R2.e_x(R2.e_y)", "R2.e_x(R2.dx)", "R2.e_x(None)", "R2.x(1)", "R2.x()", "R2.x(R2.e_x)", "R2.e_x()", "R2.e_x(1, 2)", "R2.dx(None)", "R2.dx()",
    "R2.dx(R2.x)", "R2.dx(1)", "R2.dx(R2.e_x, R2.e_y)", "(R2.x*R2.dx)(R2.e_x)", "TensorProduct(R2.dx, R2.dy)(R2.e_x)",
    "TensorProduct(R2.dx, R2.dy)(None, R2.e_y)", "TensorProduct(R2.dx, R2.dy)()", "TensorProduct(R2.dx, R2.dy)(R2.e_x, R2.e_y, R2.e_x)",
    "WedgeProduct(R2.dx, R2.dy)(R2.e_y, R2.e_x)", "WedgeProduct(R2.dx, R2.dy)(R2.e_x)", "covariant_order(x)", "covariant_order(x, True)",
    "covariant_order(R2.x, True)", "contravariant_order(x, True)", "contravariant_order(R2.e_x**2)", "contravariant_order(R2.dx**2)",
    "covariant_order(R2.dx**2)", "covariant_order(x**R2.dx)", "covariant_order(R2.e_x**2)", "covariant_order(R2.dx + R2.x)",
    "covariant_order(R2.dx*R2.dy)", "contravariant_order(R2.e_x*R2.e_y)", "contravariant_order(R2.e_x + 1)",
    "R2.x.rcall(x)", "(R2.x + x).rcall(R2.e_x)", "x.rcall(1)", "(x + Lambda(y, 2*y)).rcall(p)", "Tuple(R2.dx, x).rcall(R2.e_x)",
    "R2.x.subs(R2.x, R2.y)", "R2.dx.subs(R2.x, R2.y)", "R2.dx.subs(R2.x, R2.dx)", "TensorProduct(R2.dx, R2.dy).subs(R2.dx, R2.x)",
    "WedgeProduct(R2.dx, R2.dy).subs(R2.dx, 2)", "R2.e_x.subs(R2_r, R2_p)", "cs.base_scalar(0).subs(x, y)", "cs.subs(x, y)",
    "Commutator(R2.e_x, R2.e_r).subs(R2.e_x, R2.e_y)", "LieDerivative(R2.e_x, R2.dx).subs(R2.dx, R2.x)", "R2.x.diff(x)", "(x*R2.x).diff(x)",
    "R2.x.diff(R2.x)", "(R2.x**2).diff(R2.x)", "R2.x.doit()", "Commutator(R2.e_x, R2.e_r).doit()", "R2.x.expand()",
    "sorted([R2.y, R2.x, R2.r], key=default_sort_key)", "R2.x + R2.y + R2.r + R2.theta", "R2.x.is_real", "sin(R2.x)",
]


def run(code):
    fresh_state()
    names = dict(vars(sp), **locals_())
    vec = {"op": "eval", "args": [{"str": code}], "params": {}}
    try:
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            v = eval(code, names)  # noqa: S307
            text = sp.srepr(v)
            for n in SYSTEMS:
                text = text.replace(sp.srepr(names[n]), n)
            text = re.sub(r"dummy_index=-?\d+", "dummy_index=", text)
            v = [sp.sstr(v), text, sp.latex(v)]
    except Exception as exc:  # noqa: BLE001: the exception is the answer
        vec["out"] = {"error": type(exc).__name__}
        return vec
    vec["out"] = {"list": [{"str": t} for t in v]}
    return vec


def main():
    codes = [f"({v})({s})" if v.startswith("R2.e") and v.count(" ") == 0 and "*" not in v and "/" not in v
             else f"({v}).rcall({s})" for v in VECTORS for s in SCALARS]
    codes += [f"Commutator({a}, {b})" for a in VECTORS for b in VECTORS]
    codes += [f"Commutator({a}, {b}).rcall({s})" for a in VECTORS[2:] for b in VECTORS[:5] for s in ("R2.x", "f(R2.r)", "R2.theta*x")]
    codes += FORMS
    codes += [f"({w}).rcall({v})" for w in FORMS for v in VECTORS]
    codes += [f"({w}).rcall({a}, {b})" for w in FORMS for a in VECTORS[:5] for b in VECTORS[1:6]]
    codes += [f"WedgeProduct(R2.dx, R2.dy, R2.dr).rcall({v})" for v in ("R2.e_x, R2.e_y, R2.e_r", "R2.e_y, R2.e_r", "R2.e_x")]
    codes += [f"{o}({w})" for o in FUNCTIONS[:2] for w in FORMS + VECTORS + SCALARS]
    codes += [f"vectors_in_basis({v}, {s})" for v in VECTORS + FORMS[:4] for s in ("R2_r", "R2_p")]
    codes += [f"vectors_in_basis({v}, {s})" for v in ("R3_r.e_x", "R3_s.e_r", "R3_c.e_psi + R3_c.e_z", "R3_s.phi*R3_s.e_theta")
              for s in ("R3_r", "R3_c", "R3_s")]
    codes += [f"{v}({s})" for v in ("R3_r.e_x", "R3_s.e_r", "R3_s.e_theta", "R3_c.e_psi", "R3_c.e_z")
              for s in ("R3_r.x", "R3_r.z", "R3_c.psi", "R3_c.rho*R3_c.z", "R3_s.theta", "f(R3_s.r, R3_s.phi)")]
    codes += [f"LieDerivative({v}, {w})" for v in VECTORS[:6] for w in FORMS[:14] + SCALARS[:6] + VECTORS]
    codes += CODES
    codes += [f"{o}({w})" for o in FUNCTIONS[3:] for w in METRICS]
    codes += [f"BaseCovarDerivativeOp(R2_r, {i}, {c})" for i in ("0", "1") for c in CONNECTIONS]
    codes += [f"BaseCovarDerivativeOp(R2_r, 0, {c}).rcall({s})" for c in CONNECTIONS for s in SCALARS[:6] + VECTORS[:3] + VECTORS[4:6]]
    codes += [f"CovarDerivativeOp({v}, {c})" for v in VECTORS[:2] + VECTORS[4:7] + ["R2.x", "R2.dx"] for c in CONNECTIONS[:2]]
    codes += [f"CovarDerivativeOp({v}, {c}).rcall({s})" for v in VECTORS[:2] + VECTORS[4:7] for c in CONNECTIONS[:2]
              for s in SCALARS[:4] + VECTORS[:3] + VECTORS[4:5]]
    write("diffgeom", [run(c) for c in dict.fromkeys(codes)], __doc__.split("\n\n")[0])


if __name__ == "__main__":
    main()
