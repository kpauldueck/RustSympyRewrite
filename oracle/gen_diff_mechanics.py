"""Differential vectors for sympy.physics.mechanics: KanesMethod,
LagrangesMethod and Linearizer with the options that SymPy's own tests leave
out, and what they stand on (`linear_eq_to_matrix`, `Matrix.inv` over
polynomial domains, `permutation_matrix`).

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_mechanics.py

Writes oracle/diff/core_mechanics.json, replayed by
crates/rsympy-core/tests/diff_mechanics.rs, which builds the same systems.
"""

import sympy as sp
from sympy import Matrix, Rational, S, cos, sin, sqrt, symbols
from sympy.physics.mechanics import (Force, KanesMethod, LagrangesMethod, Particle, Point,
                                     ReferenceFrame, RigidBody, Torque, dynamicsymbols, inertia)
from sympy.physics.mechanics.functions import _validate_coordinates
from sympy.physics.mechanics.linearize import permutation_matrix
from sympy.solvers.solveset import linear_eq_to_matrix

from exprenc import vector, write

VECTORS = []
t = dynamicsymbols._t
q1, q2, u1, u2, u3, f = dynamicsymbols("q1 q2 u1 u2 u3 f")
m, l, g, k, i = symbols("m l g k i")
x, y, z = symbols("x y z")


def show(o):
    """The answer as plain values."""
    if isinstance(o, sp.MatrixBase):
        return (*o.shape, *o)
    if isinstance(o, (list, tuple)):
        return tuple(show(x) for x in o)
    if isinstance(o, dict):
        return tuple((show(k), show(v)) for k, v in o.items())
    return o


def push(op, args, fn, **params):
    VECTORS.append(vector(op, args, lambda *a: show(fn(*a)), **params))


# ---------------------------------------------------------------------------
# the matrices underneath

def inv(method, n, *entries):
    push("inv", [n, *entries], lambda n, *e: Matrix(n, n, e).inv(method), method=method)


inv(None, 1, m)
inv(None, 2, 2*m, m, m, m)
inv(None, 2, x, y, z, 1)
inv(None, 2, x + 1, Rational(1, 2), x, y/3)
inv(None, 2, 1/x, y, 0, 2/(x + y))
inv(None, 2, x, 2*x, y, 2*y)
inv(None, 2, 0, 0, x, 1)
inv(None, 3, x, 0, 1, 0, y, z, 1, 1, 0)
inv(None, 3, 0, x, 0, y, 0, 0, 0, 0, z)
inv(None, 2, cos(x), sin(x), -sin(x), cos(x))
inv(None, 2, sqrt(2)*x, 1, 0, sqrt(2))
inv("DM", 2, x, y, 1, x)
inv("GE", 2, x, y, 1, x)
inv("LU", 2, x, y, 1, x)

for eqs, syms in [
        ([x + 2*y - 3, z*x - y], [x, y]),
        ([x + 2*y - 3, z*x - y], [y, x]),
        ([sp.Eq(x, y + 1), S(4), x*(y + 1) - x*y], [x, z]),
        ([x*y], [x, y]),
        ([sin(x)], [x]),
        ([x + y], [x, x]),
        ([], [x])]:
    push("linear", [list(eqs), list(syms)], lambda e, s: linear_eq_to_matrix(e, s))

for a, b in [([x, y, z], [z, x, y]), ([x, y], [x, y]), ([x, y], [x, z]), ([x, y], [x])]:
    push("permutation", [a, b], permutation_matrix)

for q, u, aux in [
        ([q1], [u1], []), ([q1, q1], [u1], []), ([q1], [u1, u1], []), ([q1], [q1], []),
        ([q1], [u1], [u1]), ([q1], [u1], [u3]), ([x], [u1], []), ([q1], [x], []),
        ([q1.diff(t)], [u1], []), ([q1 + 1], [], [])]:
    push("validate", [q, u, aux],
         lambda q, u, aux: _validate_coordinates(q, u, u_auxiliary=aux))


# ---------------------------------------------------------------------------
# systems

def kane(call, kd=None, aux=False, dependent=None, acceleration=False, explicit=True,
         solver="LU", loads=True):
    """A rod that turns by q1 with a bead q2 away on it."""
    N = ReferenceFrame("N")
    A = N.orientnew("A", "Axis", [q1, N.z])
    A.set_ang_vel(N, u1*N.z)
    O = Point("O")
    O.set_vel(N, u3*N.y if aux else 0)
    P = O.locatenew("P", q2*A.x)
    P.set_vel(A, u2*A.x)
    P.v1pt_theory(O, N, A)
    C = O.locatenew("C", l*A.x)
    C.v2pt_theory(O, N, A)
    rod = RigidBody("rod", C, A, 2*m, (inertia(A, 0, i, i), C))
    bead = Particle("bead", P, m)
    kd = kd or [q1.diff(t) - u1, q2.diff(t) - u2]
    kwargs = {}
    if aux:
        kwargs["u_auxiliary"] = [u3]
    if dependent:
        kwargs["u_dependent"] = [u2]
        kwargs["velocity_constraints"] = [dependent]
        if acceleration:
            kwargs["acceleration_constraints"] = [dependent.diff(t)]
    km = KanesMethod(N, [q1, q2], [u1] if dependent else [u1, u2], kd_eqs=kd,
                     explicit_kinematics=explicit, kd_eqs_solver=solver,
                     constraint_solver=solver, **kwargs)
    forces = [Force(P, f*A.x - m*g*N.y), Torque(A, -k*q1*N.z)] if loads else None
    return call(km, [rod, bead], forces)


def lagrange(call, constraint=None, holonomic=True, force=False):
    """A bead at (q1, q2) in the plane, held by a constraint."""
    N = ReferenceFrame("N")
    P = Point("O").locatenew("P", q1*N.x + q2*N.y)
    P.set_vel(N, q1.diff(t)*N.x + q2.diff(t)*N.y)
    kwargs = {}
    if constraint is not None:
        kwargs["hol_coneqs" if holonomic else "nonhol_coneqs"] = [constraint]
    if force:
        kwargs["forcelist"] = [(P, f*N.x - k*q2.diff(t)*N.y)]
        kwargs["frame"] = N
    L = m*(q1.diff(t)**2 + q2.diff(t)**2)/2 + m*g*q1
    return call(LagrangesMethod(L, [q1, q2], **kwargs))


ATTRIBUTES = ["mass_matrix", "forcing", "mass_matrix_full", "forcing_full"]


def attributes(o, names):
    return [getattr(o, n) for n in names]


SYSTEMS = [
    ({}, []),
    ({"loads": False}, []),
    ({"explicit": False}, [2*q1.diff(t) - u1, q2.diff(t) - u2 - u1]),
    ({"explicit": True}, [2*q1.diff(t) - u1 + sin(q1), q2.diff(t)*cos(q1) - u2]),
    ({"solver": "GJ"}, [2*q1.diff(t) - u1, q2.diff(t) - u2 - u1]),
    ({"solver": "wrong"}, []),
    ({}, [q1.diff(t)**2 - u1, q2.diff(t) - u2]),
    ({}, [q1.diff(t) - u1]),
    ({"aux": True}, []),
    ({"dependent": True}, [u2 - l*u1]),
    ({"dependent": True}, [u2 - q2*u1 + sin(q1)]),
    ({"dependent": True, "acceleration": True}, [u2 - q2*u1 + sin(q1)]),
    ({"dependent": True, "aux": True}, [u2 - l*u1 - u3]),
]


def options(params, exprs):
    kw = dict(params)
    if kw.get("dependent"):
        kw["dependent"] = exprs[0]
    elif exprs:
        kw["kd"] = exprs
    return kw


for params, exprs in SYSTEMS:
    def form(*exprs, params=params):
        def call(km, bodies, loads):
            fr = km.kanes_equations(bodies, loads)
            names = ATTRIBUTES + (["auxiliary_eqs"] if params.get("aux") else [])
            return [*fr, *attributes(km, names), km.kindiffdict()]
        return kane(call, **options(params, list(exprs)))
    push("kane", exprs, form, call="equations", **params)

for params, exprs in [SYSTEMS[0], SYSTEMS[2], SYSTEMS[9]]:
    for method in [None, "LU", "GE", "ADJ"]:
        def rhs(*exprs, params=params, method=method):
            def call(km, bodies, loads):
                km.kanes_equations(bodies, loads)
                return km.rhs(method)
            return kane(call, **options(params, list(exprs)))
        push("kane", exprs, rhs, call="rhs", method=method, **params)

# (each operating point is one dict or two)
POINT = [[q1, S(0)], [q2, l], [u1, S(0)], [u2, S(0)], [q1.diff(t), S(0)], [q2.diff(t), S(0)],
         [u1.diff(t), S(0)], [u2.diff(t), S(0)]]
for params, exprs in [SYSTEMS[0], SYSTEMS[3], SYSTEMS[9]]:
    for point in [[], POINT, POINT[:3]]:
        for a_and_b in [False, True]:
            if a_and_b and not point:
                continue
            def linearize(point, *exprs, params=params, a_and_b=a_and_b):
                def call(km, bodies, loads):
                    km.kanes_equations(bodies, loads)
                    half = len(point)//2
                    op_point = [dict(map(tuple, point[:half])), dict(map(tuple, point[half:]))]
                    return km.linearize(op_point=op_point, A_and_B=a_and_b)
                return kane(call, **options(params, list(exprs)))
            push("kane", [point, *exprs], linearize, call="linearize", a_and_b=a_and_b, **params)

for call_name in ["mass_matrix", "forcing", "auxiliary_eqs", "rhs", "to_linearizer",
                  "kindiffdict", "linearize"]:
    def early(name=call_name):
        def call(km, *_):
            v = getattr(km, name)
            return v() if callable(v) else v
        return kane(call)
    push("kane", [], early, call="early", name=call_name)

CIRCLE = q1**2 + q2**2 - l**2
for constraint, holonomic, force in [
        (None, True, False), (None, True, True), (CIRCLE, True, False), (CIRCLE, True, True),
        (q1.diff(t)*q2 - l*q2.diff(t), False, True)]:
    params = {"holonomic": holonomic, "force": force}
    exprs = [] if constraint is None else [constraint]

    def form(*exprs, params=params):
        def call(lm):
            return [lm.form_lagranges_equations(), *attributes(lm, ATTRIBUTES), lm.lam_vec]
        return lagrange(call, *exprs, **params)
    push("lagrange", exprs, form, call="equations", **params)
    for method in [None, "LU", "ADJ"]:
        def rhs(*exprs, params=params, method=method):
            def call(lm):
                lm.form_lagranges_equations()
                return lm.rhs(method)
            return lagrange(call, *exprs, **params)
        push("lagrange", exprs, rhs, call="rhs", method=method, **params)
    for sol_type in ["dict", "Matrix", "wrong"]:
        def solve(point, *exprs, params=params, sol_type=sol_type):
            def call(lm):
                lm.form_lagranges_equations()
                return lm.solve_multipliers(op_point=dict(map(tuple, point)), sol_type=sol_type)
            return lagrange(call, *exprs, **params)
        push("lagrange", [[[q1, l], [q2, S(0)]], *exprs], solve, call="solve", sol_type=sol_type,
             **params)
    for split in ["none", "some", "speeds", "wrong"]:
        def linearize(*exprs, params=params, split=split):
            def call(lm):
                lm.form_lagranges_equations()
                parts = {
                    "none": ([q1, q2], [], [q1.diff(t), q2.diff(t)], []),
                    "some": ([q2], [q1], [q2.diff(t)], [q1.diff(t)]),
                    "speeds": ([q1, q2], [], [q2.diff(t)], [q1.diff(t)]),
                    "wrong": ([q2], [q2], [q2.diff(t)], [q2.diff(t)]),
                }[split]
                q_ind, q_dep, qd_ind, qd_dep = parts
                return lm.linearize(q_ind=q_ind, q_dep=q_dep, qd_ind=qd_ind, qd_dep=qd_dep)
            return lagrange(call, *exprs, **params)
        push("lagrange", exprs, linearize, call="linearize", split=split, **params)

write("mechanics", VECTORS,
      "KanesMethod, LagrangesMethod, Linearizer and what they stand on.")
