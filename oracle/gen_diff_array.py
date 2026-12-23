"""Differential vectors for sympy.tensor.array: the four classes of arrays,
their operators, indices, slices and methods, the products, contractions,
diagonals, permutations and derivatives, ArrayComprehension, and Indexed
with an array.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_array.py

Writes oracle/diff/core_array.json, replayed by
crates/rsympy-core/tests/diff_array.rs. Each vector is Python code for
`parse_expr(code, LOCALS, transformations=())`. An answer is recorded as text
(`show`), which tells `int`s from Integers and names the class of an array.
"""

import itertools
import random

import sympy as sp
from sympy.parsing.sympy_parser import parse_expr
from sympy.tensor.array import ArrayComprehension, NDimArray

from exprenc import enc, vector, write

R = random.Random(20251223)
LOCALS = {n: sp.Symbol(n) for n in "xyzij"}
LOCALS.update(f=sp.Function("f"), n=sp.Symbol("n", integer=True, positive=True),
              ArrayComprehension=ArrayComprehension)

IMMUTABLE = ["Array", "ImmutableSparseNDimArray"]
MUTABLE = ["MutableDenseNDimArray", "MutableSparseNDimArray"]
CLASSES = IMMUTABLE + MUTABLE


def has_array(e):
    return isinstance(e, NDimArray) or any(map(has_array, e.args))


def show(o):
    if isinstance(o, NDimArray):
        flat = [o[o._get_tuple_index(i)] for i in range(len(o))] if o.shape else [o[()]]
        shape = o.shape if isinstance(o.shape, tuple) else tuple(o.shape)
        return f"{type(o).__name__}([{', '.join(map(show, flat))}], [{', '.join(map(show, shape))}])"
    if isinstance(o, sp.Basic):
        if has_array(o) or isinstance(o, ArrayComprehension):
            return f"{type(o).__name__} {o}"
        return enc(o)
    if o is None or isinstance(o, (bool, int)):
        return repr(o)
    if isinstance(o, str):
        return "'" + o + "'"
    if isinstance(o, (list, tuple)):
        items = ", ".join(map(show, o))
        return f"[{items}]" if isinstance(o, list) else f"({items})"
    if isinstance(o, (set, frozenset)):
        return "{" + ", ".join(sorted(map(show, o))) + "}"
    raise TypeError(f"cannot show a {type(o)}")


def ev(code):
    r = parse_expr(code, LOCALS, transformations=())
    return show(r)


SCALARS = ["0", "1", "2", "-3", "x", "y", "x*y", "x + 1", "Rational(1, 2)", "sin(x)", "x**2", "0", "0"]


def nested(shape):
    if not shape:
        return R.choice(SCALARS)
    return "[" + ", ".join(nested(shape[1:]) for _ in range(shape[0])) + "]"


SHAPES = [(1,), (2,), (3,), (2, 2), (2, 3), (3, 2), (1, 3), (2, 2, 2), (2, 1, 3), (3, 3), (2, 2, 2, 2)]


def array(shape=None, classes=CLASSES):
    shape = shape or R.choice(SHAPES)
    cls = R.choice(classes)
    if R.random() < 0.6:
        return f"{cls}({nested(shape)})", shape
    n = 1
    for d in shape:
        n *= d
    return f"{cls}([{', '.join(R.choice(SCALARS) for _ in range(n))}], {shape})", shape


def index(shape):
    parts = []
    for d in shape[:R.randint(1, len(shape))]:
        k = R.random()
        if k < 0.5:
            parts.append(str(R.randint(-d - 1, d)))
        elif k < 0.6:
            parts.append(R.choice(["i", "j", "n", "i + 1", "Integer(0)", "-n"]))
        else:
            sl = [R.choice(["", str(R.randint(-d - 1, d + 1))]) for _ in range(2)]
            if R.random() < 0.4:
                sl.append(R.choice(["2", "-1", "-2", "1", "3"]))
            parts.append(":".join(sl))
    return ", ".join(parts)


def axes(shape, groups):
    left = list(range(len(shape)))
    out = []
    for _ in range(groups):
        if len(left) < 2:
            break
        k = 2 if R.random() < 0.8 else min(3, len(left))
        g = R.sample(left, k)
        if R.random() < 0.95:
            left = [i for i in left if i not in g]
        out.append(tuple(g))
    return out


FIXED = r"""
Array([])|Array([], (0,3))|str(Array([], (0,3)))|Array([], (0,3)).tolist()|Array([], (3,0)).tolist()|Array([], (3, 0))
Array([]).tolist()|Array(x)|Array(x)[()]|Array(x)[0]|Array(x).tolist()|str(Array(x))|len(Array(x))|Array(x).rank()
Array([1, [2, 3]])|Array([[1, 2], [3]])|Array([1, 2], (3,))|Array([1, 2], ())|Array([1], ())|Array([1, 2], (0,))
Array([1, 2], x)|Array([1, 2], (x,))|Array([1, 2], 2)|Array([1, 2], Integer(2))|Array(5, (1,))|Array()
MutableDenseNDimArray()|MutableDenseNDimArray([1, 2, 3], (2, 2))|MutableDenseNDimArray([1, 2, 3], ())|MutableSparseNDimArray()
MutableDenseNDimArray([1, 2, 3], (2, 2))[1, 1]|ImmutableSparseNDimArray()|ImmutableSparseNDimArray(0)|len(ImmutableSparseNDimArray(0))
Array('')|Array(None)|Array([None])|Array(range(4))|Array(range(4), (2, 2))|Array(range(0))
Array(Array([[1, x]]))|Array([Array([1, 2]), Array([x, y])])|Array([Array([1, 2]), [x, y]])|Array((1, (2, 3)))
Array(ImmutableSparseNDimArray([7]))|Array(ImmutableSparseNDimArray([7]), (1,))|MutableDenseNDimArray(MutableSparseNDimArray([7, 0]), (2,))
Array(MutableSparseNDimArray([[0, 1], [2, 0]]), (2, 2))|ImmutableSparseNDimArray(ImmutableSparseNDimArray(0))
ImmutableSparseNDimArray({(0, 1): x, (1, 1): 2}, (2, 2))|MutableSparseNDimArray({(0, 1): x, 3: 2}, (2, 2))
ImmutableSparseNDimArray({1: x}, (2,))|ImmutableSparseNDimArray({1: 0}, (2,))|ImmutableSparseNDimArray({(0, 0, 0): 1}, (2, 2))
ImmutableSparseNDimArray(Dict((1, x)), (3,))|ImmutableSparseNDimArray(Dict(((0, 1), x)), (2, 2))|Array({0: 5})
Array([(x + 1)*x, 1], (2,)).expand()|Array([1, 2])**2|2**Array([1, 2])|Array([1, 2])//2|Array([1, 2]) % 2|+Array([1])|~Array([1])
Array([1, 2]) + 1|1 + Array([1, 2])|x + Array([1, 2])|Array([1, 2]) - x|Array([1, 2]) == [1, 2]|[1, 2] == Array([1, 2])
Array([1, 2]) == x|x == Array([1, 2])|Array([1, 2]) != 3|(1, 2) == Array([1, 2])|Tuple(1, 2) == Array([1, 2])
Array([1, 2]) == Tuple(1, 2)|Array([1, 2]) == None|1/Array([1, 2])|x/Array([1, 2])|Array([1, 2])*[1]|[1]*Array([1, 2])
Array([1, 2])/[1]|Array([1, 2])*Array([1, 2])|(1,)*Array([1])|Array([1, 2])/Array([1, 2])|Array([1, 2])*'x'|'x'*Array([1])
Array([1, 2])/0|ImmutableSparseNDimArray([1, 0])/0|MutableDenseNDimArray([1, 2])/2|2.0*MutableDenseNDimArray([1, x])
ImmutableSparseNDimArray([1, 0])*0|0*Array([x, y])|Array([1, x])*oo|bool(Array([]))|bool(Array([0]))|not Array([])
Array.zeros(2, 3)|Array.zeros(0)|Array.zeros()|Array.zeros(0, 2)|Array.zeros(x)|ImmutableSparseNDimArray.zeros(2, 3)
ImmutableSparseNDimArray.zeros()|MutableDenseNDimArray.zeros(2)|MutableSparseNDimArray.zeros(2, 2)|Array([1, 2]).zeros(1)
MutableDenseNDimArray.zeros(Integer(2), 2)|MutableDenseNDimArray.zeros()|MutableSparseNDimArray.zeros()
Array([1, 2]).reshape()|Array([1, 2]).reshape(3)|Array([1, 2]).reshape(2, 1)|ImmutableSparseNDimArray([1, 2]).reshape(3)
MutableDenseNDimArray([1, 2]).reshape(Integer(2), 1)|Array([1, 2]).tomatrix()|Array([1, 2]).transpose()
Array([]).applyfunc(sin)|Array(x).applyfunc(sin)|MutableDenseNDimArray(x).applyfunc(sin)|ImmutableSparseNDimArray([0, x]).applyfunc(sin)
ImmutableSparseNDimArray([0, x]).applyfunc(cos)|Array([0, x]).applyfunc(f)|MutableDenseNDimArray([1, 2]).conjugate()
Array([[I, x], [1, 2]]).adjoint()|Array([I, x]).conjugate()|Array([I, x]).adjoint()|ImmutableSparseNDimArray([[I, 0], [1, 2]]).adjoint()
Array([1, 2]).shape|MutableDenseNDimArray([1, 2]).shape|MutableDenseNDimArray(Array([1, 2])).shape|Array([1, x]).free_symbols
MutableDenseNDimArray([x, y]).free_symbols|MutableDenseNDimArray([1, y]).free_symbols|MutableSparseNDimArray([1, y]).free_symbols
Array([1, x]).args|ImmutableSparseNDimArray([1, x]).args|Array([1, x]).is_zero|Array([1, x]).is_commutative|Array([1]).nope
Array([x, y]).subs(x, 1)|Array([x, y]).subs(x, y)|ImmutableSparseNDimArray([x, y]).subs(x, 0)|Array([x, y]).has(x)|Array([x, y]).has(z)
Array([x, y]).xreplace({x: y})|Array([x, y]).atoms()|Array([x, y]).doit()|Array([Integral(x, x), y]).doit()|Tuple(Array([1]), x).subs(x, 2)
x in Array([x, y])|z in Array([x, y])|1 in MutableDenseNDimArray([1, 2])|Array([1, 2]) in Array([[1, 2], [3, 4]])
Array([1, 2])[x > 1]|Array([1, 2])['a']|Array([1, 2])[x]|Array([1, 2])[1.0]|Array([[1, 2], [3, 4]])[[0, 1]]|Array([[1, 2], [3, 4]])[[0]]
Array([1, 2])[i].subs(i, 0)|Array([1, 2])[i].subs(i, 5)|Array([[1, x], [y, 2]])[i, j].subs({i: 0, j: 1})|Array([[1, x], [y, 2]])[0, j].subs(j, 1)
Array([[x, x**2], [y, 2]])[i, j].diff(x)|Array([[1, x], [y, 2]])[i, j].free_symbols|Array([x, y])[i] + 1|MutableDenseNDimArray([x, y])[i]
Array([[1, x], [y, 2]])[i, 5]|Array([[1, x], [y, 2]])[-n, 0]|Array([[1, x], [y, 2]])[n, 0]|Array([1, 2])[i, j]
tensorproduct()|tensorproduct(x)|tensorproduct([1, x])|tensorproduct((1, x))|tensorproduct(2, x)|tensorproduct(2, [1, x])|tensorproduct([1, x], y)
tensorproduct(2, x, [1, x], y)|tensorproduct(x, 'y')|tensorproduct(None)|tensorproduct(Array([1, 2]), ImmutableSparseNDimArray([1, 0]))
tensorproduct(MutableSparseNDimArray([1, 0]), ImmutableSparseNDimArray([1, 0]))|tensorproduct(MutableDenseNDimArray([1, 0]), [x])
tensorcontraction([[1, 2], [3, x]], (0, 1))|tensorcontraction(x, (0, 1))|tensorcontraction([[1, 2], [3, x]], 0)|tensorcontraction([[1, 2], [3, x]], ())
tensorcontraction([[1, 2], [3, x]], (0,))|tensorcontraction([[1, 2], [3, x]], (0, 2))|tensorcontraction([[1, 2], [3, x]], (0, -1))
tensorcontraction([[1, 2, 3], [3, x, 4]], (0, 1))|tensorcontraction([[1, 2], [3, x]])|tensorcontraction([[1, 2], [3, x]], (0, 1), (0, 1))
tensordiagonal([[1, 2], [3, x]], (0, 1))|tensordiagonal(Array([[1, 2], [3, x]]), (0, 1))|tensordiagonal(Array([[1, 2], [3, x]]), (0,))
tensordiagonal(Array([[1, 2], [3, x]]), (0, 0))|tensordiagonal(Array([[1, 2], [3, x]]), (0, 2))|tensordiagonal(Array([[1, 2], [3, x]]), (0, -1))
tensordiagonal(Array([[1, 2], [3, x]]), 0)|tensordiagonal(Array([[1, 2], [3, x]]))|tensordiagonal(Array([[1, 2, 3], [3, x, 4]]), (0, 1))
permutedims([[1, 2], [3, x]], (1, 0))|permutedims([[1, 2], [3, x]], (0, 0))|permutedims([[1, 2], [3, x]], (0, 2))|permutedims([[1, 2], [3, x]], (0,))
permutedims([[1, 2], [3, x]])|permutedims(Array([[1, 2], [3, x]]), index_order_old='ij', index_order_new='ji')
permutedims(Array([[1, 2], [3, x]]), index_order_old='ij', index_order_new='jk')|permutedims(Array([[1, 2], [3, x]]), index_order_old='ij')
permutedims(Array([[1, 2], [3, x]]), index_order_old='ii', index_order_new='ij')|permutedims([[1, 2], [3, x]], index_order_old='ij', index_order_new='ji')
permutedims(Array([[1, 2], [3, x]]), (0, 1), index_order_old='ij')|permutedims(Array(x), ())
derive_by_array(x*y, [x, y])|derive_by_array(x*y, x)|derive_by_array([x*y, x], x)|derive_by_array([x*y, x], [x, y])|derive_by_array(x, [x + 1])
derive_by_array(x, [1])|derive_by_array(x*y, [[x, y], [z, x]])|derive_by_array(ImmutableSparseNDimArray([x*y, 0, x]), [x, y])
derive_by_array(MutableDenseNDimArray([x*y, 0]), [x, y])|derive_by_array(MutableDenseNDimArray([x*y, x]), [x, y])|derive_by_array(1, [x])
derive_by_array(ImmutableSparseNDimArray([x*y, 0, x]), x)|derive_by_array(x, ImmutableSparseNDimArray([x]))|derive_by_array(x, x + 1)
diff(Array([x, y]), x)|diff(x**2, Array([x, y]))|diff(x**2, [[x, y]])|diff(x**2, ([x, y], 2))|diff(x**2*y, [[x, y], 2])|diff(y, Array([x]))
diff(x**2, Array([x, y]), 2)|diff(Array([x**3, y]), x, 2)|diff(Array([x**3, y]), x, y)|diff(Array([x**3, y]), z)|diff(ImmutableSparseNDimArray([x**3, y]), z)
diff(Array([x, y]), Array([x, y]))|diff(MutableDenseNDimArray([x, 1]), x)|Array([x, 1]).diff(x)|Array([x, 1]).diff()|Array([x, y]).diff()
Array([x*y, 1]).diff(x, y)|Array([x*y, 1]).diff((x, 2))|Array([x, y]).diff(x, 0)|Array([x, y]).diff(x, evaluate=False)|Array([f(x), y]).diff(x)
Array([x, y]).diff(x, evaluate=False).doit()|diff(f(x), Array([x, y]))|diff(f(x), Array([x, y]), evaluate=False)|diff(f(x)*y, Array([x, y])).subs(x, 1)
diff(x**n, Array([x, y]), n)|diff(x**2, Array([x, y]), evaluate=False).doit()|diff(x*y, Array([x, y]), evaluate=False).subs(y, 3)
diff(x*y*z, Array([x, y]), z)|diff(x*y*z, z, Array([x, y]))|(x**2).diff(Array([x]))|(x**2).diff([[x]])|(x*y).diff(((x, y),))
ArrayComprehension(x + i, (i, 1, 3))|ArrayComprehension(10*i + j, (i, 1, 2), (j, 1, 3)).doit()|ArrayComprehension(i*j, (i, 1, 2), (j, 1, n)).doit()
ArrayComprehension(i, (i, 1, 3)).shape|ArrayComprehension(i*j, (i, 1, 2), (j, 1, n)).shape|ArrayComprehension(i, (i, 1, 3)).tolist()
ArrayComprehension(i, (i, 3, 1))|ArrayComprehension(i, (i, 1))|ArrayComprehension(i, i)|ArrayComprehension(i, (i, 1, 2.5))|ArrayComprehension(i, (i, 1, i))
ArrayComprehension(i*z, (i, 1, n)).free_symbols|len(ArrayComprehension(i, (i, 1, 3)))|len(ArrayComprehension(i, (i, 1, n)))|bool(ArrayComprehension(i, (i, 1, 3)))
ArrayComprehension(i, (i, 1, n)).tolist()|ArrayComprehension(i, (i, 1, n)).subs(n, 3)|ArrayComprehension(i, (i, 1, n)).subs(n, 3).doit()
ArrayComprehension(i, (i, 1, 3)).rank()|ArrayComprehension(i, (i, 1, 3)).variables|ArrayComprehension(i, (i, 1, 3)).limits|ArrayComprehension(i)
ArrayComprehension(i, (i, 1, 3)).function|ArrayComprehension(i, (i, 1, 3)).is_shape_numeric|ArrayComprehension(i)
tensordiagonal(eye(2), (0, 1))|tensordiagonal(eye(2), (0, 2))|tensordiagonal(Matrix([[1, 2], [3, x]]), (0, -1))|tensordiagonal(Matrix([[1, 2]]), (0, 1))
tensorproduct(eye(2), [x, 1])|tensorcontraction(Matrix([[1, 2], [3, x]]), (0, 1))|tensorproduct(Matrix([x, 1]), Matrix([[y, 2]]))
latex(Array(x**2))|pretty(Array(x**2))
latex(Array([x, y/2, 3]))|pretty(Array([x, y/2, 3]))
latex(Array([x]))|pretty(Array([x]))
latex(Array([[x, 1/y], [z, 2]]))|pretty(Array([[x, 1/y], [z, 2]]))
latex(Array([[x, 1/y]]))|pretty(Array([[x, 1/y]]))
latex(Array([[x], [y]]))|pretty(Array([[x], [y]]))
latex(Array([[[x, 1], [2, y**2]], [[3, 4], [5, 6]]]))|pretty(Array([[[x, 1], [2, y**2]], [[3, 4], [5, 6]]]))
latex(Array([[[x]]]))|pretty(Array([[[x]]]))
latex(Array([[[x, y]], [[1, 2]]]))|pretty(Array([[[x, y]], [[1, 2]]]))
latex(Array(range(16), (2, 2, 2, 2)))|pretty(Array(range(16), (2, 2, 2, 2)))
latex(Array([[[[x, y]]]]))|pretty(Array([[[[x, y]]]]))
latex(Array(range(12), (1, 2, 3, 2)))|pretty(Array(range(12), (1, 2, 3, 2)))
latex(Array(range(11)))|pretty(Array(range(11)))
latex(Array(range(22), (2, 11)))|pretty(Array(range(22), (2, 11)))
latex(Array([], (0, 2)))|pretty(Array([], (0, 2)))
latex(Array(range(32), (2, 2, 2, 2, 2)))|pretty(Array(range(32), (2, 2, 2, 2, 2)))
latex(MutableDenseNDimArray([[x, 2], [3, y]]))|pretty(MutableDenseNDimArray([[x, 2], [3, y]]))
latex(ImmutableSparseNDimArray([[x, 0], [0, 2]]))|pretty(ImmutableSparseNDimArray([[x, 0], [0, 2]]))
latex(MutableSparseNDimArray([1, 0, x]))|pretty(MutableSparseNDimArray([1, 0, x]))
latex(Array([[1, 2], [3, 4]]).as_mutable())|pretty(Array([[1, 2], [3, 4]]).as_mutable())
latex(Array([[1, 2], [3, x]]), mode='inline')|latex(Array([[1, 2], [3, x]]), mat_delim='(')|latex(Array([[1, 2], [3, x]]), mat_delim='')
latex(Array([[1, 2], [3, x]]), mat_delim=None)|latex(Array([1, x]), mat_str='array')|latex(Matrix([[1, 2]]), mat_str='array')|latex(Matrix([[1, 2]]), mat_delim='(')
latex(Array([1, x]), mat_delim='<')|pretty(Array([[[x, 1/y]], [[1, 2]]]), use_unicode=True)|srepr(MutableDenseNDimArray([1, x]))|srepr(MutableSparseNDimArray([1, 0]))|str(MutableDenseNDimArray([1, x]))|sstr(MutableSparseNDimArray([1, 0]))|str([MutableDenseNDimArray([1, x])])
""".strip()


def cases():
    out = [c for line in FIXED.split("\n") for c in line.split("|") if c]
    for _ in range(260):
        a, shape = array()
        out.append(f"{a}[{index(shape)}]")
    for _ in range(60):
        a, shape = array()
        b, _ = array(shape if R.random() < 0.9 else None)
        out.append(f"{a} {R.choice('+-')} {b}")
        out.append(f"{a} == {b}")
        out.append(R.choice(["{a}*{s}", "{s}*{a}", "{a}/{s}", "-{a}"]).format(
            a=a, s=R.choice(["2", "x", "x + 1", "0", "1.5", "Rational(2, 3)", "Integer(0)"])))
    for cls, other in itertools.product(CLASSES, CLASSES):
        a = f"{cls}([[1, 0, x], [2, 3, 0]])"
        out += [f"{a} == {other}([[1, 0, x], [2, 3, 0]])", f"{other}({a}, (2, 3))", f"{other}([7, 0]) + {cls}([1, x])"]
        if "Sparse" in other or "Sparse" not in cls:
            out.append(f"{other}({a})")
    for _ in range(80):
        a, shape = array()
        out.append(f"{a}{R.choice(['.tolist()', '.rank()', '.as_mutable()', '.as_immutable()', '.applyfunc(sin)', '.applyfunc(cos)', '.transpose()', '.shape', '.reshape(2, 3)', '.reshape(4)', '.reshape(6)', '._get_tuple_index(1)', '.diff(x)', '.diff(y)'])}")
        out.append(f"str({a})")
        out.append(f"len({a})")
    for _ in range(50):
        (a, _), (b, _) = array(), array(R.choice(SHAPES[:5]))
        out.append(f"tensorproduct({a}, {b})")
    for name in ("tensorcontraction", "tensordiagonal"):
        for _ in range(60):
            shape = R.choice([(2, 2), (3, 3), (2, 2, 2), (2, 3, 2), (2, 2, 2, 2), (3, 2, 2, 3), (2, 3, 3, 2, 1)])
            a, _ = array(shape)
            ax = axes(shape, R.randint(1, 2))
            out.append(f"{name}({', '.join([a, *map(str, ax)])})")
    for _ in range(50):
        a, shape = array()
        out.append(f"permutedims({a}, {R.sample(range(len(shape)), len(shape))})")
    for _ in range(40):
        a, _ = array(R.choice(SHAPES[:8]))
        out.append(f"derive_by_array({a}, {R.choice(['[x, y]', 'x', 'Array([[x, y], [z, x]])', 'Array([y])'])})")
        b, _ = array(R.choice(SHAPES[:8]), IMMUTABLE)
        out.append(f"diff({b}, {R.choice(['x', 'Array([x, y])', 'x, 2', 'x, y', '(x, 2), Array([x, y])'])})")
    return list(dict.fromkeys(out))


if __name__ == "__main__":
    vectors = []
    for code in cases():
        v = vector("eval", [code], ev)
        if v["out"] == {"error": "RecursionError"}:
            continue
        vectors.append(v)
    write("array", vectors, "sympy.tensor.array")
