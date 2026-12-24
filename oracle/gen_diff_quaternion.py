"""Differential vectors for `sympy.algebras.quaternion`, where SymPy's own tests leave branches uncovered.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_quaternion.py

Writes oracle/diff/core_quaternion.json, replayed by
crates/rsympy-core/tests/diff_quaternion.rs. Ops:

- `eval`: the code run with `from sympy import *` and the names of `locals_()`;
- `print`: (`str`, `srepr`, `latex`) of what the code gives.
"""

import warnings

import sympy as sp
from sympy import I, Quaternion, Rational, S, Symbol, symbols

from exprenc import fresh_state, value, write

x, y = symbols("x y")
r, t = symbols("r t", real=True)
p = Symbol("p", positive=True)
A = Symbol("A", commutative=False)

NAMES = [f"q{i}" for i in range(1, 10)]


OTHERS = ["2", "x", "I", "2 + 3*I", "I*r", "0.5", "Rational(1, 3)", "r*t", "0", "A", "2.5", "x + I", "1j"]

UNARY = [
    "-{}", "{}.norm()", "{}.normalize()", "{}.inverse()", "{}.exp()", "{}.log()", "conjugate({})",
    "{}._eval_conjugate()", "{}.args", "{}.a", "{}.d", "{}.real_field", "{}.is_commutative",
    "{}.angle()", "{}.axis()", "{}.is_pure()", "{}.is_zero_quaternion()",
    "{}.scalar_part()", "{}.vector_part()", "{}.index_vector()", "{}.mensor()", "{}.to_axis_angle()",
    "{}.pow_cos_sin(2)", "{}.pow_cos_sin(x)", "{}.pow_cos_sin(Rational(1, 2))", "{}.subs(r, 2)",
    "{}.subs({{x: 1, r: t}})", "{}.evalf()", "{}.evalf(5)", "{}.n(30)", "{}.diff(r)", "{}.diff(x)",
    "{}.diff(r, 2)", "{}.to_euler('zyx')", "{}.to_euler('ZYZ')", "{}.to_euler('XYZ')",
    "{}.to_euler('zyz', angle_addition=False)", "{}.to_euler('xyx', avoid_square_root=True)",
    "{}.to_euler('xzy', angle_addition=False, avoid_square_root=True)", "{}.to_euler('zzx')",
    "{}.to_euler('abc')", "{}.to_euler('Zyz')", "{}.to_euler(2)", "{}.expand()", "{}.doit()",
    "Quaternion.rotate_point((1, 2, 3), {})", "Quaternion.rotate_point((r, x, 0), {})", "{}.has(r)",
    "{}.xreplace({{r: x}})", "{}.is_zero", "{}.is_real", "sqrt({})", "exp({})", "abs({})", "{} == q1", "{} != q1",
    "sin({})", "re({})", "{}.pow(x)", "{}.pow(True)", "{}.pow('2')", "{}.pow([1])", "{}.nope",
]
EXPONENTS = ["0", "1", "2", "-1", "-3", "5", "x", "Rational(1, 2)", "2.0", "0.5", "Integer(3)", "oo", "I"]
BINARY = ["{} + {}", "{} - {}", "{} * {}", "{} / {}"]
PAIRS = [
    "{}.arc_coplanar({})", "{}.parallel({})", "{}.orthogonal({})", "{}.add({})", "{}.mul({})",
    "Quaternion.vector_coplanar({}, {}, q9)", "{} % {}", "{} // {}",
]
CODES = [
    "Quaternion()", "Quaternion(1)", "Quaternion(x, y)", "Quaternion(A, 1, 2, 3)", "Quaternion(1, A)",
    "Quaternion(b=2, d=x)", "Quaternion(1, 2, 3, 4, 5, 6, 7)", "Quaternion(1, 2, 3, 4, foo=1)",
    "Quaternion('x', '1/2')", "Quaternion([1])", "Quaternion(1, 2, 3, 4, norm=sqrt(30))",
    "Quaternion(1, 2, 3, 4, norm=5)", "Quaternion(1, 2, 3, 4, norm=-2)", "Quaternion(1, 2, 3, 4, norm=x)",
    "Quaternion(1, 2, 3, 4, norm=A)", "Quaternion(x, r, 0, 0, norm=1)", "Quaternion(x, r, 0, 0, norm=p).norm()",
    "Quaternion(x, r, 0, 0, norm=-1)", "Quaternion(x, r, 0, 0, norm=r)", "Quaternion(x, r, 0, 0, norm=1).inverse()",
    "Quaternion(x, r, 0, 0, norm=2).normalize()", "Quaternion(x, r, 0, 0, norm=1)*Quaternion(x, 1, 0, 0, norm=2)",
    "(Quaternion(x, r, 0, 0, norm=1)*Quaternion(x, 1, 0, 0, norm=2)).norm()",
    "Quaternion(x, r, 0, 0, norm=3).log()", "Quaternion(r, t, 0, 0, norm=1).subs(r, t).norm()",
    "Quaternion(r, t, 0, 0, norm=1)**2", "(Quaternion(r, t, 0, 0, norm=2)**2).norm()",
    "(Quaternion(r, t, 0, 0, norm=2)**-1).norm()", "(-Quaternion(r, t, 0, 0, norm=2)).norm()",
    "conjugate(Quaternion(r, t, 0, 0, norm=2)).norm()", "Quaternion(r, t, 0, 0, norm=2).conjugate()",
    "Quaternion.from_euler((r, t, 1), 'xyz')", "Quaternion.from_euler([pi/2, 0, 0], 'XYZ')",
    "Quaternion.from_euler([pi/2, pi/3, pi/6], 'zxz')", "Quaternion.from_euler([1, 2], 'xyz')",
    "Quaternion.from_euler([1, 2, 3], 'xxz')", "Quaternion.from_euler([1, 2, 3], 'xYz')",
    "Quaternion.from_euler([1, 2, 3], 'xy')", "Quaternion.from_euler([1, 2, 3], 2)",
    "Quaternion.from_euler([0.1, 0.2, 0.3], 'ZYX')",
    "Quaternion.from_axis_angle((1, 0, 0), pi/3)", "Quaternion.from_axis_angle((1, 2, 3), x)",
    "Quaternion.from_axis_angle((sqrt(3)/3, sqrt(3)/3, sqrt(3)/3), 2*pi/3)",
    "Quaternion.from_axis_angle((r, t, 0), 1)", "Quaternion.from_axis_angle((0.5, 0, 0), 1)",
    "Quaternion.from_axis_angle((1, 0), 1)", "Quaternion.from_axis_angle((0, 0, 0), 1)",
    "Quaternion.rotate_point((1, 0, 0), ((0, 0, 1), pi/2))", "Quaternion.rotate_point((1, 0), q1)",
    "q1 == Quaternion(1, 2, 3, 4, real_field=False)", "Quaternion(1, I)*Quaternion(I, 1)",
    "Quaternion(1, I, real_field=False)*Quaternion(I, 1)", "I*Quaternion(1, 2, 3, 4, real_field=False)",
    "Quaternion(1, 2, 3, 4, real_field=False)*(2 + 3*I)", "Quaternion(1, 2, 3, 4, real_field=False) + I",
    "Quaternion(1, 2, 3, 4, real_field=False) - x", "Quaternion(1, 2, 3, 4, real_field=False).to_euler('xyz')",
    "Quaternion(1, 2, 3, 4)**2**2", "2**q1", "x**q1", "(q1 + q2).norm()", "[q1, q2]", "q1 in {q1}",
    "Quaternion.from_Matrix([1, 2, 3, 4])", "Quaternion.from_Matrix([1, 2, 3])", "Quaternion.from_Matrix([1, 2])",
    "Quaternion.norm(q1)", "Quaternion.add(q1, 2)", "Quaternion._generic_mul(q1, q2)", "q1 + 'x'", "'2'*q1",
    "q1*[1]", "q1 + None", "Eq(q1, q1)", "Eq(q1, q2)", "q1 < q2", "bool(q1)", "Add(q1, x)", "Mul(q1, x)",
    "Add(q1, q2)", "Mul(2, q1)", "Mul(q1, q2)", "Pow(q1, 2)", "x*q1*y", "q1*x*y", "x + q1 - x",
    "Quaternion(sqrt(2), 1, 0, 0).norm()", "Quaternion(cos(r), sin(r), 0, 0).norm()",
]


def locals_():
    """The names the codes use, made anew for each (diff_quaternion.rs has its own copy)."""
    return {
        "x": x, "y": y, "r": r, "t": t, "p": p, "A": A,
        "q1": Quaternion(1, 2, 3, 4),
        "q2": Quaternion(x, r, S.Half, 0),
        "q3": Quaternion(0, r, t, p),
        "q4": Quaternion(1, I, 0, 2, real_field=False),
        "q5": Quaternion(S(3) / 5, 0, S(4) / 5, 0),
        "q6": Quaternion(1.5, -2.0, 0.25, 1),
        "q7": Quaternion(0, 0, 0, 0),
        "q8": Quaternion(Rational(1, 2), 0, 0, 0),
        "q9": Quaternion(0, 1, 0, 0),
    }


def run(op, code):
    fresh_state()
    vec = {"op": op, "args": [{"str": code}], "params": {}}
    names = dict(vars(sp), **locals_())
    try:
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            v = eval(code, names)  # noqa: S307
            if op == "print":
                v = (str(v), sp.srepr(v), sp.latex(v))
    except Exception as exc:  # noqa: BLE001: the exception is the answer
        vec["out"] = {"error": type(exc).__name__}
        return vec
    vec["out"] = value(v)
    return vec


def main():
    codes = [u.format(n) for u in UNARY for n in NAMES]
    codes += [f"{n}**{e}" for n in NAMES for e in EXPONENTS]
    codes += [b.format(n, o) for b in BINARY for n in NAMES for o in NAMES[:6] + OTHERS]
    codes += [b.format(o, n) for b in BINARY for n in NAMES for o in OTHERS]
    codes += [b.format(n, o) for b in PAIRS for n in NAMES for o in NAMES[:4]]
    codes += CODES
    vectors, dropped = [], []
    for code in codes:
        try:
            v = run("eval", code)
        except (TypeError, AssertionError) as exc:  # a result with no encoding
            dropped.append((code, exc))
            continue
        vectors.append(v)
    for code in NAMES + ["x*q1", "q1/2", "Quaternion(-x, x + 1, -2, x/2)", "2*q2 + x", "Quaternion(1, x*y, 1/x, -1.5)",
                         "[q1]", "(q8,)", "Quaternion(sin(x), x**2, sqrt(x), 0)"]:
        vectors.append(run("print", code))
    for code, exc in dropped:
        print("left out:", code, str(exc)[:100])
    write("quaternion", vectors, __doc__.split("\n\n")[0])


if __name__ == "__main__":
    main()
