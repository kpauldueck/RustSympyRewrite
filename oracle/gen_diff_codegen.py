"""Differential vectors for `sympy.codegen`: the special functions of C,
NumPy and SciPy, the rewriting optimizations and the syntax tree.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_codegen.py

Writes oracle/diff/core_codegen.json, replayed by
crates/rsympy-core/tests/diff_codegen.rs. A vector is one operation of the
kind SymPy's own tests are recorded as: `op` is `call`, `method`, `getattr`,
`getitem` or `cmp`, `args` the object and the arguments, and `params` has the
`target` (a dotted name, a method, an attribute or an operator) and the
`names` of the keyword arguments, whose values are the last of `args`. Objects of sympy.codegen are written
`sympy.codegen.ast.Variable(...)`, with the values of their fields.
"""

import importlib
import itertools
import warnings

import sympy as sp
from sympy import (Basic, Dummy, E, Float, I, Integer, Rational, S, Symbol,
                   Tuple, cos, exp, log, nan, oo, pi, sin, sinc, sqrt, symbols, zoo)
from sympy.codegen import ast, cfunctions, cnodes, fnodes, numpy_nodes, rewriting, scipy_nodes
from sympy.codegen.approximations import SumApprox  # noqa: F401 (the module must import)
from sympy.core.function import Application
from sympy.printing.repr import srepr  # noqa: F401

import exprenc
from exprenc import fresh_state, write

x, y, z = symbols("x y z")
p = Symbol("p", positive=True)
r = Symbol("r", real=True)
n = Symbol("n", integer=True)


class Skip(Exception):
    pass


def enc(e):
    """The test encoding of a Basic object that may hold objects of
    sympy.codegen."""
    cls = type(e)
    if e.has(Dummy):
        raise Skip
    if cls.__module__.startswith("sympy.codegen."):
        path = f"{cls.__module__}.{cls.__qualname__}"
        if isinstance(e, ast.String):
            return f"{path}({e.text!r})"
        if isinstance(e, fnodes._literal):
            return f"{path}({srepr(e).split('(', 1)[1]}"
        return f"{path}({', '.join(map(enc, e.args))})"
    if any(type(a).__module__.startswith("sympy.codegen.") for a in sp.preorder_traversal(e)):
        if not e.args or cls.__name__ not in vars(sp):
            raise Skip
        return f"{cls.__name__}({', '.join(map(enc, e.args))})"
    return exprenc.enc(e)


def value(v):
    if isinstance(v, sp.Rational) and max(abs(v.p), v.q) > 10**4000:
        raise Skip  # (more digits than Python turns into text)
    if isinstance(v, Basic):
        return {"expr": enc(v)}
    if isinstance(v, bool):
        return {"bool": v}
    if v is None:
        return {"none": None}
    if isinstance(v, int):
        return {"int": str(v)}
    if isinstance(v, float):
        return {"float": repr(v)}
    if isinstance(v, str):
        return {"str": v}
    if isinstance(v, tuple):
        return {"tuple": list(map(value, v))}
    if isinstance(v, list):
        return {"list": list(map(value, v))}
    if isinstance(v, dict):
        return {"dict": [[value(k), value(w)] for k, w in v.items()]}
    raise Skip


OUT = []
SEEN = set()
# Errors are kept up to this number for a target and an exception: the
# products of arguments below raise most of them many times.
ERRORS = 8
RAISED = {}


def add(op, target, args, kwargs, f):
    try:
        a = [value(v) for v in args]
        a += [value(v) for v in kwargs.values()]
    except Skip:
        return None
    names = " ".join(kwargs)
    key = repr((op, target, a, names))
    if key in SEEN:
        return None
    SEEN.add(key)
    fresh_state()
    result = None
    try:
        result = f()
        out = value(result)
    except (Skip, RecursionError):
        return None
    except Exception as exc:
        out = {"error": type(exc).__name__}
        count = RAISED[op, target, out["error"]] = RAISED.get((op, target, out["error"]), 0) + 1
        if count > ERRORS:
            return None
    OUT.append({"op": op, "args": a, "params": {"target": target, "names": names}, "out": out})
    return result


def call(target, *args, **kwargs):
    mod, name = target.rsplit(".", 1)
    f = getattr(importlib.import_module("sympy.codegen." + mod), name)
    return add("call", "sympy.codegen." + target, args, kwargs, lambda: f(*args, **kwargs))


def method(e, name, *args, **kwargs):
    return add("method", name, (e,) + args, kwargs, lambda: getattr(e, name)(*args, **kwargs))


def attr(e, name):
    return add("getattr", name, (e,), {}, lambda: getattr(e, name))


def cmp(a, sign, b):
    return add("cmp", sign, (a, b), {}, lambda: (a == b) if sign == "==" else (a != b))


def text(e):
    add("text", "str", (e,), {}, lambda: str(e))
    add("text", "repr", (e,), {}, lambda: repr(e))


# ---------------------------------------------------------------------------
# functions

UNARY = [cfunctions.expm1, cfunctions.log1p, cfunctions.exp2, cfunctions.log2,
         cfunctions.log10, cfunctions.Sqrt, cfunctions.Cbrt, scipy_nodes.cosm1,
         cfunctions.isnan, cfunctions.isinf]
BINARY = [cfunctions.hypot, numpy_nodes.logaddexp, numpy_nodes.logaddexp2,
          numpy_nodes.maximum, numpy_nodes.minimum, scipy_nodes.powm1]
ARGS = [x, p, r, n, S.Zero, S.One, Integer(-1), Integer(2), Integer(3), Integer(8), Integer(10),
        Integer(100), Rational(1, 2), Rational(-1, 2), Rational(1, 1000), Float("0.5"),
        Float("1e-20"), Float("2.5", 30), oo, -oo, zoo, nan, E, pi, I, I*pi, sqrt(2),
        x + 1, 2*x, x**2, x + y, exp(x), exp(x) - 1, log(x), 2**x, 10**x, 2*pi, x*y]
REWRITES = {
    "expm1": ["exp", "tractable"], "log1p": ["log", "tractable"], "exp2": ["Pow", "tractable"],
    "log2": ["log", "tractable"], "log10": ["log", "tractable"], "Sqrt": ["Pow", "tractable"],
    "Cbrt": ["Pow", "tractable"], "hypot": ["Pow", "tractable"], "fma": ["tractable"],
    "logaddexp": ["log"], "logaddexp2": ["log"], "maximum": ["Max"], "minimum": ["Min"],
    "cosm1": ["cos"], "powm1": ["Pow"], "isnan": ["exp"], "isinf": ["exp"],
}


def function_vectors():
    exprs = []
    for cls in UNARY:
        name = f"{cls.__module__[len('sympy.codegen.'):]}.{cls.__name__}"
        for a in ARGS:
            exprs.append(call(name, a))
            exprs.append(call(name, a, evaluate=False))
        call(name)
        call(name, x, y)
    pairs = list(itertools.product([x, p, S.Zero, S.One, Integer(2), Integer(3), Float("0.5"),
                                    Rational(1, 2), oo, 2*x, x + 1, log(x)], repeat=2))
    for cls in BINARY:
        name = f"{cls.__module__[len('sympy.codegen.'):]}.{cls.__name__}"
        for a, b in pairs:
            exprs.append(call(name, a, b))
        for a, b in pairs[::5]:
            exprs.append(call(name, a, b, evaluate=False))
        call(name, x)
        call(name, x, y, z)
    for args in itertools.product([x, S.Zero, Integer(2), 2*y], repeat=3):
        exprs.append(call("cfunctions.fma", *args))
    for i, e in enumerate(exprs):
        if not isinstance(e, Application) or not type(e).__module__.startswith("sympy.codegen."):
            continue
        for rule in REWRITES[type(e).__name__]:
            method(e, "rewrite", rule)
        for prop in () if i % 4 else ("is_real", "is_extended_real", "is_finite", "is_zero", "is_positive",
                     "is_nonnegative", "is_negative", "is_commutative", "is_number", "args"):
            attr(e, prop)
        if i % 4 == 0:
            text(e)
        if hasattr(e, "expand"):
            method(e, "expand")
            method(e, "expand", func=True)
            method(e, "diff", x)
            method(e, "diff", x, x)
            method(e, "diff", y)
            method(e, "evalf")
            method(e, "evalf", 30)
            for k in (1, 2, 3, 4):
                method(e, "fdiff", k)
        method(e, "subs", x, S.One)
        method(e, "subs", x, Rational(1, 3))


# ---------------------------------------------------------------------------
# rewriting

OPTIMS = ["exp2_opt", "sinc_opt1", "sinc_opt2", "sinc_opts", "log2_opt", "log2const_opt",
          "logsumexp_2terms_opt", "expm1_opt", "cosm1_opt", "powm1_opt", "log1p_opt",
          "logaddexp_opt", "logaddexp2_opt", "optims_c99", "optims_numpy", "optims_scipy"]
TO_OPTIMIZE = [
    2**x, 2**(x + y) + 1, 3**x, x**2, 2**(2*x) - 1, 5*2**x,
    log(x)/log(2), log(x + 1)/log(2), 3*log(x)/log(2), log(x)*log(y)/log(2), log(4)/log(2),
    log(x)/log(2) + log(y)/log(2), log(2)/log(x), log(2), log(x)/log(3),
    exp(x) - 1, exp(x) + 1, 2*exp(x) - 2, 3*exp(x) - 2, 1 - exp(x), exp(x) + exp(y) - 2,
    exp(x + y) - 1, exp(x)*y - y, x*exp(y) - x + 1, exp(x)**2 - 1, 3*exp(x) + 2*exp(y) - 5,
    exp(2*x) - 1 + x, sin(exp(x) - 1), (exp(x) - 1)**2, exp(x) - exp(1), 2.0*exp(x) - 2.0,
    exp(x) - 1 + cos(x) - 1, exp(x) + cos(y) - 2,
    cos(x) - 1, 1 - cos(x), 2*cos(x) - 2, cos(x)*y - y, cos(x) + 1, cos(x)**2 - 1,
    x**y - 1, 1 - x**y, 2*x**y - 2, z*x**y - z, x**2 - 1, x**y + 1,
    log(x + 1), log(1 - x), log(2*x + 1), log(x + y + 1), log(x + 2), log(3*x + 3),
    log(1 + x**2), 3*log(1 + x), log(1 + exp(x)),
    log(exp(x) + exp(y)), log(exp(x) + exp(2*y)), log(exp(x) + 1), log(2*exp(x) + exp(y)),
    log(exp(x) + exp(y) + 1), 2*log(exp(x) + exp(y)), log(2**x + 2**y), log(2**x + 2**y)/log(2),
    3*log(2**x + 2**y)/log(2), log(2**x + 3**y)/log(2), log(exp(3) + exp(4)),
    sin(x)/x, sin(2*x)/x, sin(2*x)/(2*x), y*sin(x)/x, sin(x + 1)/(x + 1), sin(x)/y,
    sin(pi*x)/x, sin(x)/x + sin(y)/y, x/sin(x), sin(2*x)/(3*x), sin(x)*cos(x)/x,
    x, S.One, x + y, Integer(3)*x, sinc(x),
]


def rewriting_vectors():
    for e, name in itertools.product(TO_OPTIMIZE, OPTIMS):
        opt = getattr(rewriting, name)
        opts = opt if isinstance(opt, tuple) else (opt,)
        add("optimize", name, (e,), {}, lambda: rewriting.optimize(e, opts))
    for limit in (0, 1, 2, 3, 5):
        opt = rewriting.create_expand_pow_optimization(limit, base_req=lambda b: b.is_Symbol)
        for e in (x**2, x**3, x**5 + x**3, 1/x, x**-3, x**-2 + 1, sin(x)**3, (x + 1)**2,
                  x**y, sqrt(x), x**2*y**3, sin(x**2), 2*x**2, x**2/y**2, x**5 + sin(x**3)**2):
            add("expand_pow", str(limit), (e,), {}, lambda: opt(e))


def approximation_vectors():
    from sympy.codegen.approximations import SeriesApprox

    for lo, hi in ((-1, 1), (0, 1), (-0.5, 0.25)):
        for reltol, max_order in ((0.5, 4), (0.05, 4), (0.05, 2), (1e-3, 6)):
            opt = SeriesApprox({x: (lo, hi)}, reltol, max_order)
            for e in (exp(x), cos(x), exp(x)*y, exp(2*x) + y, exp(x)*exp(y), 1/(x + 3), cos(x)*sin(y)):
                add("series_approx", str(max_order), (e, lo, hi, reltol), {}, lambda: opt(e))


# ---------------------------------------------------------------------------
# the syntax tree

AST = ["BreakToken", "ContinueToken", "NoneToken", "Assignment", "AddAugmentedAssignment",
       "CodeBlock", "For", "String", "QuotedString", "Comment", "Node", "Type", "IntBaseType",
       "SignedIntType", "UnsignedIntType", "FloatBaseType", "FloatType", "ComplexBaseType",
       "ComplexType", "Attribute", "Variable", "Pointer", "Element", "Declaration", "While",
       "Scope", "Stream", "Print", "FunctionPrototype", "FunctionDefinition", "Return",
       "FunctionCall", "Raise", "RuntimeError_"]
OTHERS = ["cnodes.Label", "cnodes.goto", "cnodes.struct", "cnodes.union", "cnodes.CommaOperator",
          "cnodes.PreIncrement", "cxxnodes.using", "fnodes.Program", "fnodes.use_rename",
          "fnodes.use", "fnodes.Module", "fnodes.Subroutine", "fnodes.SubroutineCall", "fnodes.Do",
          "fnodes.ArrayConstructor", "fnodes.ImpliedDoLoop", "fnodes.Extent", "fnodes.GoTo",
          "fnodes.FortranReturn", "fnodes.sum_", "fnodes.product_", "fnodes.isign",
          "fnodes.literal_sp", "fnodes.literal_dp", "pynodes.List", "abstract_nodes.List",
          "pynodes.NumExprEvaluate", "numpy_nodes.amin", "numpy_nodes.amax"]


def samples():
    """Objects of each class, for operations on them."""
    v = ast.Variable("x", type=ast.float32, attrs=[ast.value_const])
    w = ast.Variable("i", type=ast.integer, value=3)
    ptr = ast.Pointer("p", type=ast.real, attrs=[ast.pointer_const, fnodes.dimension(3, "n")])
    block = ast.CodeBlock(ast.Assignment(x, y + 1), ast.Assignment(y, z), ast.aug_assign(x, "+", z))
    loop = ast.While(x < 3, [ast.aug_assign(x, "+", 1), ast.break_])
    proto = ast.FunctionPrototype(ast.real, "foo", [r, n])
    func = ast.FunctionDefinition.from_FunctionPrototype(proto, [ast.Return(r*n)])
    return [
        ast.break_, ast.continue_, ast.none, ast.Assignment(x, y), ast.aug_assign(x, "*", y + 1),
        block, ast.CodeBlock(), ast.CodeBlock(block, loop),
        ast.For(n, sp.Range(3), [ast.aug_assign(x, "+", n)]),
        ast.For(n, Tuple(1, 2), ast.CodeBlock(loop, block)),
        ast.String("foo"), ast.String("it's"), ast.QuotedString("a\nb"), ast.Comment("c"),
        ast.Node(), ast.Node([ast.value_const]), ast.Type("foo::bar"), ast.untyped, ast.intc,
        ast.int8, ast.uint16, ast.real, ast.float32, ast.float80, ast.complex_, ast.complex64,
        ast.bool_, ast.value_const, ast.Attribute("foo", [1, x, "a"]), v, w, ptr,
        ast.Variable(x, value=2.5), ast.Variable(y, attrs=[ast.value_const, ast.pointer_const]),
        ast.Element("a", "ij"), ast.Element("a", (n + 1,), strides=(2,), offset=y),
        ast.Declaration(v), ast.Declaration(ptr), loop, ast.While(sp.true, block),
        ast.Scope(block), ast.Scope([loop]), ast.stdout, ast.Print([x, "foo"]),
        ast.Print([x], "%d\n", ast.stderr), proto, func, ast.Return(x), ast.Return(0),
        ast.FunctionCall("f", [x, 2]), ast.FunctionCall("f", [x]), ast.FunctionCall("f", []),
        ast.Raise(ast.RuntimeError_("no")), ast.RuntimeError_("no"),
        cnodes.Label("l"), cnodes.Label("l", [ast.Assignment(x, 1)]), cnodes.goto("l"),
        cnodes.struct("s", [v, w]), cnodes.union(declarations=[v]), cnodes.PreIncrement(x),
        cnodes.CommaOperator(cnodes.PreIncrement(x), y), cnodes.sizeof(ast.float32),
        fnodes.Program("p", [ast.Declaration(v), loop]), fnodes.use_rename("a", "b"),
        fnodes.use("m", rename=[("a", "b")], only=["c", fnodes.use_rename("d", "e")]),
        fnodes.Module("m", [fnodes.FortranReturn(x)], [func]),
        fnodes.Subroutine("s", [r, n], [ast.aug_assign(x, "+", 1)]),
        fnodes.SubroutineCall("s", [x, "y"]), fnodes.Do([ast.aug_assign(x, "+", n)], n, 1, 10),
        fnodes.Do([block], n, 1, 10, 2, True), fnodes.ArrayConstructor([1, 2, x]),
        fnodes.ArrayConstructor([fnodes.ImpliedDoLoop(-n, n, 1, 5, 2)]),
        fnodes.Extent(), fnodes.Extent(1, n), fnodes.assumed_size, fnodes.GoTo([1, 2], x),
        fnodes.FortranReturn(x), fnodes.FortranReturn(), fnodes.sum_(x), fnodes.sum_(x, 1),
        fnodes.product_(x, dim=2, mask=y > 1), fnodes.isign(x, y), fnodes.merge(x, y, x > y),
        fnodes.literal_dp("1.5"), fnodes.literal_sp(2), fnodes.bind_C("n"), fnodes.bind_C(),
        numpy_nodes.amin(x), numpy_nodes.amax(x, 0),
        importlib.import_module("sympy.codegen.pynodes").List(1, x),
        importlib.import_module("sympy.codegen.cxxnodes").using(ast.float32, "f"),
    ]


def ast_vectors():
    objs = samples()
    values = [None, "x", "a b", 3, -1, 2.5, x, x + 1, n, Tuple(1, 2), [x, y], (n, "a"), [], "xy",
              ast.none, ast.String("s"), ast.float32, ast.Variable("v"), ast.break_,
              [ast.Assignment(x, 1)], ast.CodeBlock(), sp.true, x > 1]
    names = ["ast." + c for c in AST] + OTHERS
    for name in names:
        call(name)
        for v in values:
            call(name, v)
        for a, b in itertools.product(values[::4] + ["f"], values[::2]):
            call(name, a, b)
        for a, b, c in itertools.product(["f", x, ast.real], ["g", x, 1, ast.real, None],
                                         [[x], [n, r], "h", 2, None]):
            call(name, a, b, c)
        call(name, "f", foo=1)
        call(name, "f", name="g")
    call("ast.FunctionDefinition", ast.real, "f", [r], [ast.Return(r)])
    call("ast.FunctionDefinition", ast.real, "f", [r], [ast.Return(r)], [ast.value_const])
    call("ast.FloatType", "f16", 16, nmant=10, nexp=5)
    call("ast.FloatType", "f16", 16, 10)
    call("ast.Variable", x, attrs=[ast.value_const], type=ast.real, value=4)
    for e in objs:
        text(e)
        attrs = {"args", "is_Atom"}
        attrs |= set(getattr(e, "_fields", ()))
        if isinstance(e, ast.AssignmentBase):
            attrs |= {"lhs", "rhs", "op", "binop"}
        if isinstance(e, ast.CodeBlock):
            attrs |= {"left_hand_sides", "right_hand_sides"}
        for a in sorted(attrs):
            attr(e, a)
        if isinstance(e, ast.Token):
            method(e, "kwargs")
            method(e, "kwargs", ("name", "attrs"))
        if isinstance(e, ast.Node):
            for a in ("value_const", "dimension", ast.value_const, ast.String("pointer_const")):
                method(e, "attr_params", a)
        if isinstance(e, ast.Variable):
            method(e, "as_Declaration")
            method(e, "as_Declaration", value=42, type=ast.int8)
            method(e, "as_Declaration", foo=1)
        method(e, "subs", x, y)
        method(e, "xreplace", {x: Integer(5)})
        method(e, "has", x)
        cmp(e, "==", None)
    for a, b in itertools.product(objs, repeat=2):
        if objs.index(a) % 3 == 0:
            cmp(a, "==", b)
    cmp(ast.none, "!=", None)
    for a, b in [(ast.Type("real"), ast.real), (ast.real, ast.Type("real")),
                 (ast.String("a"), ast.QuotedString("a")), (ast.String("a"), "a"),
                 (fnodes.literal_dp(1), Float(1)), (Float(1), fnodes.literal_sp(1)),
                 (fnodes.literal_dp(1), 1), (fnodes.literal_dp(1), 1.0)]:
        cmp(a, "==", b)
        cmp(b, "==", a)
    lists = [[1, 2], (1, 2), Tuple(1, 2), [1, 3], [], x]
    for cls in ("pynodes", "abstract_nodes"):
        L = importlib.import_module("sympy.codegen." + cls).List
        for o in lists:
            cmp(L(1, 2), "==", o)
            cmp(o, "==", L(1, 2))
    for a, op, b in itertools.product([x, "x", x + 1, 1], "+-*/%&", [y, 2, 1.5, "y"]):
        call("ast.aug_assign", a, op, b)
    ptr = ast.Pointer("p")
    for i in (n, 3, (n, 1), [x], "ab", Tuple(1, 2)):
        add("getitem", "[]", (ptr, i), {}, lambda: ptr[i])
    A = ast.Assignment
    for blk in ([A(x, y + z), A(y, z + 1), A(z, 2)], [A(x, 1), A(y, 2), A(z, x + y)],
                [A(z, x*y), A(y, x), A(x, 3)], [A(x, y), A(y, x)], [A(x, 1), A(x, 2), A(y, x)],
                [ast.aug_assign(x, "+", 1)], [], [A(x, y + z), A(z, 1), A(p, x), A(y, z), A(r, z)]):
        add("classmethod", "ast.CodeBlock.topological_sort", (blk,), {},
            lambda: ast.CodeBlock.topological_sort(blk))
    syms = [x, r, n, p, Symbol("z", complex=True), "x", 3, 2.5, Float(2), Rational(1, 2), I, x > 1,
            None, ast.Variable("v"), 1.5 + 0]
    for s in syms:
        add("classmethod", "ast.Type.from_expr", (s,), {}, lambda: ast.Type.from_expr(s))
        for v in (None, 3, 3.0, 2.5, x, Rational(1, 3)):
            add("classmethod", "ast.Variable.deduced", (s, v), {},
                lambda: ast.Variable.deduced(s, v))
            add("classmethod", "ast.Variable.deduced", (s, v), {"cast_check": False},
                lambda: ast.Variable.deduced(s, v, cast_check=False))
    func = next(o for o in objs if type(o) is ast.FunctionDefinition)
    for o in (func, x):
        add("classmethod", "ast.FunctionPrototype.from_FunctionDefinition", (o,), {},
            lambda: ast.FunctionPrototype.from_FunctionDefinition(o))


TYPES = [ast.intc, ast.integer, ast.int8, ast.int16, ast.int64, ast.uint8, ast.uint32, ast.real,
         ast.float16, ast.float32, ast.float64, ast.float80, ast.float128, ast.float256,
         ast.complex_, ast.complex64, ast.complex128, ast.untyped]


def type_vectors():
    numbers = [0, 1, -1, 3, 127, 128, -128, -129, 255, 256, 2**31, 2**63, -2**63, 1.0, 2.5, -0.1,
               0.1, 1e-40, 1e40, 1e5, 65504, 12345.67894, 0.123456, S.Zero, Integer(7),
               Rational(1, 3), Float("0.1", 30), Float("0.123456789012345649"), pi, sqrt(2), oo,
               -oo, float("inf"), I, 1 + 2*I, Float(1.5) + Float(0.25)*I, x, "3", None]
    for t in TYPES:
        for a in ("min", "max", "tiny", "eps", "dig", "decimal_dig", "max_exponent",
                  "min_exponent"):
            if hasattr(t, a):
                attr(t, a)
        for v in numbers:
            method(t, "cast_nocheck", v)
            method(t, "cast_check", v)
        for v in (2.5, 0.1, 12345.67894):
            method(t, "cast_check", v, 1e-3)
            method(t, "cast_check", v, rtol=0, atol=1)


def fortran_vectors():
    for args in [(), (1,), (3, 4), (":",), ("*",), ("n", x), ((1, 3),), ([2, n],), (fnodes.Extent(),),
                 (1,)*7, (1,)*8, ((1, 2, 3),)]:
        call("fnodes.dimension", *args)
    for args, kw in [((x, (3,)), {}), (("a", (3, 4), "in"), {}), (("a", [":"], "inout"), {}),
                     (("a", (3,), "foo"), {}), (("a", (3,), fnodes.intent_out), {}),
                     (("a", fnodes.dimension(2)), {}), (("a", ast.value_const), {}),
                     ((r, (3,)), {}), ((r, (3,)), {"value": 2, "attrs": [ast.value_const]}),
                     (("a", (3,)), {"type": ast.float32}), (("a", (3,)), {"type": ast.real, "value": 1})]:
        call("fnodes.array", *args, **kw)
    for name in ("allocated", "lbound", "ubound", "shape", "size"):
        for args in [("a",), (x,), (x, 1), ("a", 0), (x, "d", 8), (x, None, 8), ()]:
            call("fnodes." + name, *args)
    for args in [(x, y), ("a", (1, 2)), (x, y, z), (x, y, z, p), (x, y, None, p)]:
        call("fnodes.reshape", *args)
    for args in [(), ("foo",), ("",), (None,), (ast.String("a"),)]:
        call("fnodes.bind_C", *args)
    for name in ("sizeof", "alignof"):
        for a in ("x", x, ast.float32, 3):
            call("cnodes." + name, a)


def main():
    warnings.simplefilter("ignore")
    function_vectors()
    rewriting_vectors()
    approximation_vectors()
    ast_vectors()
    type_vectors()
    fortran_vectors()
    write("codegen", OUT, __doc__.split("\n\n")[0])


if __name__ == "__main__":
    main()
