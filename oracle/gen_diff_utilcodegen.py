"""Differential vectors for sympy.utilities.codegen and sympy.utilities.autowrap.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_utilcodegen.py

Writes oracle/diff/core_utilcodegen.json, replayed by
crates/rsympy-core/tests/diff_utilcodegen.rs. Each vector is a small program:
`params.steps` are calls, whose values are numbered `r0`, `r1`, ..., with
`params.args` (`a0`, ...) and earlier values as arguments:

    ["call", "utilities.codegen.make_routine", ["a0", "a1"], {"language": "a2"}]
    ["method", "r0", "dump_c", ["r1", "r2", "a3"], {}]
    ["get", "r0", "name"]
    ["files", "r0", ["r1"], ["r2"]]    what a CodeWrapper writes

The answer is the value of the last step (or the exception of any).

A Result without a name is called by the hash of its expression in SymPy;
an answer that shows such a name is left out here.

`python oracle/gen_diff_utilcodegen.py SEED FACTOR DIR` writes FACTOR times as
many vectors of another seed to DIR/core_utilcodegen.json.
"""

import importlib
import io
import os
import pathlib
import random
import re
import sys
import tempfile

import sympy as sp
from sympy import (Abs, And, Eq, Float, Function, I, Integer, MatrixSymbol, Mod, Ne, Not, Or,
                   Piecewise, Rational, S, Symbol, atan2, ceiling, cos, exp, floor, log, pi,
                   sin, sqrt)
from sympy.tensor import Idx, IndexedBase

import exprenc
from exprenc import write

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent / "suite"))
import codec  # noqa: E402

STRESS = len(sys.argv) > 1
SEED = int(sys.argv[1]) if STRESS else 0
FACTOR = float(sys.argv[2]) if STRESS else 1
VECTORS = []
SEEN = set()
R = random.Random()
CODEGEN = "utilities.codegen."
AUTOWRAP = "utilities.autowrap."
LANGUAGES = ["C", "C89", "C99", "F95", "Julia", "Octave", "Rust"]

x, y, z, X = sp.symbols("x y z X")
n, m = sp.symbols("n m", integer=True)
f = Function("f")
A, B, C = (MatrixSymbol(k, *shape) for k, shape in
           (("A", (2, 2)), ("B", (2, 2)), ("C", (n, m))))
i, j = Idx("i", n), Idx("j", (1, m))
p, q, r = (IndexedBase(k) for k in "pqr")
P2 = IndexedBase("P2", shape=(n, m))


def resolve(path):
    parts = path.split(".")
    for cut in range(len(parts) - 1, 0, -1):
        try:
            v = importlib.import_module(".".join(["sympy", *parts[:cut]]))
        except ImportError:
            continue
        for part in parts[cut:]:
            v = getattr(v, part)
        return v
    if parts[0] == "io":
        return io.StringIO
    return getattr(sys.modules["builtins"], parts[-1])


def files(w, routines, helpers):
    """What w.wrap_code writes before it runs a compiler."""
    here = os.getcwd()
    with tempfile.TemporaryDirectory() as d:
        os.chdir(d)
        try:
            if type(w).__name__ == "UfuncifyCodeWrapper":
                w._generate_code(routines, helpers)
                w._prepare_files(routines, "wrapped_1")
            else:
                w._generate_code(routines[0], list(helpers))
                w._prepare_files(routines[0])
            return [(k, pathlib.Path(k).read_text()) for k in sorted(os.listdir("."))]
        finally:
            os.chdir(here)


def run(steps, args):
    values = {f"a{k}": a for k, a in enumerate(args)}

    def look(v):
        return [look(u) for u in v] if isinstance(v, list) else values[v]

    for k, step in enumerate(steps):
        match step:
            case ["call", path, pos, kw]:
                v = resolve(path)(*look(pos), **{a: look(b) for a, b in kw.items()})
            case ["method", o, name, pos, kw]:
                v = getattr(values[o], name)(*look(pos), **{a: look(b) for a, b in kw.items()})
            case ["get", o, name]:
                v = getattr(values[o], name)
            case ["files", w, routines, helpers]:
                v = files(values[w], look(routines), look(helpers))
        values[f"r{k}"] = v
    return v


class Program:
    """Collects the steps and args of a vector."""

    def __init__(self):
        self.steps, self.args = [], []

    def ref(self, v):
        if isinstance(v, Ref):
            return v.name
        if isinstance(v, list) and any(isinstance(u, Ref) for u in v):
            return [self.ref(u) for u in v]
        self.args.append(v)
        return f"a{len(self.args) - 1}"

    def step(self, *step):
        self.steps.append(list(step))
        return Ref(f"r{len(self.steps) - 1}")

    def call(self, path, *pos, **kw):
        return self.step("call", path, [self.ref(a) for a in pos],
                         {k: self.ref(v) for k, v in kw.items()})

    def method(self, o, name, *pos, **kw):
        return self.step("method", o.name, name, [self.ref(a) for a in pos],
                         {k: self.ref(v) for k, v in kw.items()})

    def get(self, o, name):
        return self.step("get", o.name, name)

    def text(self, o, name, *pos, **kw):
        """What a dump method writes."""
        out = self.call("io.StringIO")
        self.method(o, name, pos[0], out, *pos[1:], **kw)
        return self.method(out, "getvalue")

    def add(self, op):
        vec = {"op": op, "args": [], "params": {
            "args": [codec.Codec().encode(a) for a in self.args], "steps": self.steps}}
        key = repr(vec)
        if key in SEEN:
            return
        SEEN.add(key)
        exprenc.fresh_state()
        args = [codec.decode(a) for a in vec["params"]["args"]]
        try:
            out = run(self.steps, args)
        except Exception as exc:  # noqa: BLE001: the exception is the answer
            vec["out"] = {"error": type(exc).__name__}
        else:
            vec["out"] = lists(codec.Codec().encode(out))
            # (the texts of sets have the order of their hashes)
            if re.search(r"(result|out)_\d{5}|, \{\w+, \w+", repr(vec["out"])):
                return
        VECTORS.append(vec)


def lists(v):
    """An encoded value with its sets as sorted lists."""
    if isinstance(v, list):
        return [lists(u) for u in v]
    if not isinstance(v, dict):
        return v
    ((tag, v),) = v.items()
    if tag == "set":
        return {"list": sorted(lists(v), key=lambda u: str(*u.values()))}
    return {tag: lists(v)}


class Ref:
    def __init__(self, name):
        self.name = name


def times(k):
    return range(int(k * FACTOR))


def maybe(chance, **kw):
    return kw if R.random() < chance else {}


# ---------------------------------------------------------------------------
# expressions

def number():
    return R.choice([S(2), S(-3), Rational(1, 3), Rational(-7, 2), Float(0.5), Float(1e-10),
                     pi, S.Exp1, S.Catalan, S.EulerGamma, S.GoldenRatio])


def atom():
    return R.choice([x, y, z, x, y, z, n, number()])


def scalar(depth=2):
    if depth == 0:
        return atom()
    a, b = scalar(depth - 1), scalar(depth - 1)
    return R.choice([
        lambda: a + b, lambda: a * b, lambda: a - b, lambda: a / b,
        lambda: a ** R.choice([S(2), b, S(-1), S.Half, S(-1) / 2, Rational(1, 3)]),
        lambda: sin(a) + cos(b), lambda: exp(a), lambda: log(b), lambda: Abs(a),
        lambda: sqrt(a), lambda: atan2(a, b), lambda: floor(a), lambda: ceiling(b),
        lambda: sp.sign(a), lambda: sp.Max(x, y, z), lambda: sp.Min(x, y),
        lambda: sp.erf(a), lambda: sp.gamma(a), lambda: sp.tanh(a), lambda: Mod(x, y),
        lambda: Piecewise((a, x < 1), (b, True)),
        lambda: Piecewise((a, And(x < 1, y > 2)), (b, Or(x > 3, Ne(y, z))), (x, True)),
        lambda: sp.factorial(n), lambda: sp.asin(a), lambda: sp.sinc(x),
    ])()


def odd():
    """What not all languages can write."""
    return R.choice([
        f(x) + y, sp.Integral(sin(x), x), sp.Derivative(f(x), x), I * x, S.Infinity,
        S.NaN, S.NegativeInfinity, S.ComplexInfinity, sp.Sum(x, (n, 1, 3)), sp.besselj(1, x),
        Symbol("lambda") + 1, Symbol("if") * x, Symbol("x_1") + Symbol("a'"), S.true, S.false,
        And(Symbol("a"), Not(Symbol("b"))), x < y, Eq(x, y), sp.ITE(x > 1, S.true, y > 2),
        sp.KroneckerDelta(n, m), sp.zeta(x), sp.LambertW(y), sp.expint(1, z), X + x,
        sp.Heaviside(x), sp.DiracDelta(x), sp.Lambda(x, x + 1), S(5), S.Zero, Integer(10) ** 20, x + 10 ** 12, sp.conjugate(x),
        x + 2 * z * f(y), Piecewise((x, x > 1), (y, x < 0)), sp.fresnels(x), n + 1, 2 * n * m,
        n / 2, Symbol("t", real=True) ** 2, A[0, 1] + x, C[1, 0], sp.Sum(p[n], (n, 0, 4)),
        sp.binomial(n, 2), sp.sec(x), sp.acosh(y), sp.cbrt(x), sp.hyper([1], [2], x),
    ])


def matrix():
    return R.choice([
        sp.Matrix([[x, y], [scalar(1), 1]]), sp.ImmutableMatrix([[x, 2], [y, z]]),
        sp.Matrix(1, 3, [x, y, z]), sp.Matrix([sin(x), 0]), sp.eye(2),
        sp.SparseMatrix([[x, 0], [0, y]]), sp.zeros(2, 2),
    ])


def matrix_expression():
    return R.choice([A, A + B, A * B, 2 * A, x * A, A.T, A.I, A[0, 0], A[:, 0], A ** 2,
                     A * B + A, sp.Identity(2) * A, sp.HadamardProduct(A, B),
                     sp.BlockMatrix([[A, B]]), sp.Trace(A), sp.Determinant(A)])


def indexed():
    lhs = R.choice([r[i], r[j], P2[i, j]])
    k = lhs.args[-1]
    rhs = R.choice([p[k], p[k] * x, p[k] + q[k], P2[i, j] * p[j], p[k] * q[j], sin(p[k]),
                    lhs + p[k], x, p[k + 1] - q[k], P2[i, j], number(), p[k] ** 2 / n,
                    Piecewise((p[k], x > 0), (q[k], True))])
    return Eq(lhs, rhs, evaluate=False)


def named(k, e):
    return Eq(Symbol(k), e, evaluate=False)


def body():
    """An expression, or a list, for a routine."""
    kind = R.randrange(14)
    if kind < 4:
        return scalar(R.choice([1, 2, 2, 3]))
    if kind < 6:
        return [named(k, scalar()) for k in R.sample("abcde", R.choice([1, 2, 3]))]
    if kind == 6:
        return [scalar(1), named("a", scalar(1))]
    if kind == 7:
        return named(R.choice(["x", "a"]), x + scalar())
    if kind == 8:
        return indexed()
    if kind == 9:
        return [indexed(), named("a", scalar(1))]
    if kind == 10:
        return odd()
    if kind == 11:
        e = R.choice([matrix, matrix_expression])()
        return Eq(MatrixSymbol("D", *e.shape), e, evaluate=False) if hasattr(e, "shape") else e
    if kind == 12:
        return R.choice([matrix, matrix_expression])()
    return [odd(), named("b", odd())] if R.random() < 0.5 else [scalar(1), scalar(1)]


def options(single=False):
    kw = {}
    if R.random() < 0.3:
        order = [x, y, z, n, m, *map(Symbol, "abcde"), p, q, r, A, B, Symbol("i")]
        R.shuffle(order)
        kw["argument_sequence"] = order[:R.choice([3, 12, 17, 17, 17, 17])]
        if R.random() < 0.3:
            kw["argument_sequence"] = tuple(kw["argument_sequence"])
    if R.random() < 0.2:
        kw["global_vars"] = R.choice(
            [(x,), [n], [Symbol("w")], *([] if single else [(x, y), [z, x]])])
    return kw


def layout():
    return {**maybe(0.6, header=R.random() < 0.3), **maybe(0.4, empty=R.random() < 0.5)}


# ---------------------------------------------------------------------------
# codegen

def whole_files():
    for _ in times(420):
        t = Program()
        language = R.choice(LANGUAGES * 3 + ["c", "f95", "rust", "OCTAVE", "Python"])
        name = R.choice(["name", "my_func"])
        pairs = (name, body())
        if R.random() < 0.15:
            pairs = [(name, body()), ("other", body())]
        kw = {**options(), **layout(), **maybe(0.2, project="a b"),
              **maybe(0.2, prefix=R.choice(["file", "dir/file"])),
              **maybe(0.15, standard=R.choice(["C89", "C99", "c99", "x"]))}
        t.call(CODEGEN + "codegen", pairs, language, **kw)
        t.add("codegen")


def dumps():
    """The files with routines made beforehand, where a Result may go
    without a name that shows."""
    classes = {
        "CCodeGen": ["dump_c", "dump_h", "dump_code"], "C89CodeGen": ["dump_c", "dump_h"],
        "C99CodeGen": ["dump_c", "dump_h"], "FCodeGen": ["dump_f95", "dump_h", "dump_code"],
        "JuliaCodeGen": ["dump_jl"], "OctaveCodeGen": ["dump_m"], "RustCodeGen": ["dump_rs"],
    }
    of = {"FCodeGen": "F95", "JuliaCodeGen": "Julia", "OctaveCodeGen": "Octave",
          "RustCodeGen": "Rust"}
    for _ in times(260):
        t = Program()
        kind = R.choice(list(classes))
        g = t.call(CODEGEN + kind, *R.choice([[], [], ["my project"]]))
        language = of.get(kind, R.choice(["C", "C99", "F95"]))
        if R.random() < 0.15:
            language = R.choice(LANGUAGES)
        routines = [t.call(CODEGEN + "make_routine", "name", body(), language=language,
                           **options())]
        if R.random() < 0.2:
            routines.append(t.method(g, "routine", "other", body(), None, None))
        t.text(g, R.choice(classes[kind]), routines, R.choice(["name", "file"]), **layout())
        t.add("dump")


def parts():
    methods = ["get_prototype", "_get_routine_opening", "_declare_arguments", "_declare_globals",
               "_declare_locals", "_call_printer", "_get_routine_ending", "get_interface"]
    for _ in times(110):
        t = Program()
        kind = R.choice(["CCodeGen", "C89CodeGen", "FCodeGen", "JuliaCodeGen", "OctaveCodeGen",
                         "RustCodeGen", "CodeGen"])
        g = t.call(CODEGEN + kind)
        made = t.method(g, "routine", "name", body(), None, None)
        t.method(g, R.choice(methods), made)
        t.add("part")
    for kind in ["CodeGen", "CCodeGen", "FCodeGen", "JuliaCodeGen", "OctaveCodeGen", "RustCodeGen"]:
        for name, args in [("_get_header", []), ("_preprocessor_statements", ["a/b"]),
                           ("_get_symbol", [x + 1]), ("_get_symbol", [Symbol("if")]),
                           ("_indent_code", ["for\n  a;\nend\nif (x) {\ny\n}\n"])]:
            t = Program()
            t.method(t.call(CODEGEN + kind, "a longer name of the project"), name, *args)
            t.add("part")


def common():
    """Generators with cse=True."""
    for _ in times(70):
        t = Program()
        g = t.call(CODEGEN + "CCodeGen", cse=True)
        a = scalar(1)
        e = R.choice([
            a ** 2 + sin(a) + 1, named("a", a ** 2 + cos(a)),
            [named("a", a + 1), named("b", sin(a) * y)], body(), [a, a ** 2],
            sp.Matrix([[a, a ** 2], [sin(a), 1]]), named("x", a * 2 + sin(a)), [],
        ])
        made = t.method(g, "routine", "name", e, *R.choice([[None, None], [None, (x,)]]))
        t.text(g, R.choice(["dump_c", "dump_h"]), [made], "file", header=False)
        t.add("cse")


def printers():
    """Generators with a printer, statements and settings of the user."""
    path = {"C89CodeGen": "printing.c.C89CodePrinter", "C99CodeGen": "printing.c.C99CodePrinter",
            "FCodeGen": "printing.fortran.FCodePrinter",
            "JuliaCodeGen": "printing.julia.JuliaCodePrinter",
            "OctaveCodeGen": "printing.octave.OctaveCodePrinter",
            "RustCodeGen": "printing.rust.RustCodePrinter"}
    for _ in times(110):
        t = Program()
        kind = R.choice(list(path))
        settings = {
            **maybe(0.7, user_functions=R.choice([{"f": "my_f"}, {"sin": "my_sin"},
                                                  {"f": "g", "exp": "e"}])),
            **maybe(0.4, precision=R.choice([5, 30])),
            **maybe(0.2, reserved_word_suffix="_u"), **maybe(0.1, error_on_reserved=True),
            **maybe(0.1, human=False), **maybe(0.1, contract=False), **maybe(0.05, unknown=1),
        }
        pr = t.call(path[kind], settings) if settings else t.call(path[kind])
        kw = {}
        if kind.startswith("C") and R.random() < 0.4:
            kw["preprocessor_statements"] = R.choice([[], ["#include <a.h>", "#define N 3"]])
        g = t.call(CODEGEN + kind, "project", pr, **kw)
        e = R.choice([named("a", f(x) + sin(y) + exp(z) * pi / 7), named("b", scalar()),
                      named("a", Symbol("if") + 1), indexed(), f(x) + Rational(1, 3), body()])
        if R.random() < 0.6:
            t.call(CODEGEN + "codegen", ("name", e), code_gen=g, **layout())
        else:
            t.call(CODEGEN + "codegen", ("name", e), R.choice(LANGUAGES), printer=pr, **layout())
        t.add("printer")
    # a generator is changed by what it has written
    for kind in path:
        for first in [named("a", X + x), named("b", Symbol("if") * x), odd(), indexed()]:
            t = Program()
            g = t.call(CODEGEN + kind)
            t.call(CODEGEN + "codegen", ("name", first), code_gen=g)
            t.call(CODEGEN + "codegen", ("name", named("a", X * x ** 2 + Symbol("if"))),
                   code_gen=g, header=False)
            t.add("twice")


def states():
    """What a generator's printer holds after some work."""
    attributes = {
        "CCodeGen": ["headers", "libraries", "_settings", "_dereference"],
        "FCodeGen": ["mangled_symbols", "used_name", "_settings", "known_functions"],
        "RustCodeGen": ["_settings", "_dereference"],
        "JuliaCodeGen": ["_settings", "known_functions"],
        "OctaveCodeGen": ["_settings", "known_functions"],
    }
    for _ in times(120):
        t = Program()
        kind = R.choice(["CCodeGen", "FCodeGen", *attributes])
        g = t.call(CODEGEN + kind)
        for _ in range(R.choice([0, 1, 1, 2])):
            e = R.choice([scalar, scalar, odd, body])()
            made = t.method(g, "routine", "name", named("a", e) if isinstance(e, sp.Expr) else e,
                            None, None)
            t.method(g, "write", [made], "name")
        name = R.choice(attributes[kind])
        v = t.get(t.get(g, "printer"), name)
        if name in ("headers", "libraries", "_dereference"):
            t.call("sorted", v)
        t.add("state")


def variables():
    """The classes of a Routine."""
    types = [None, "int", "float", "complex"]
    for _ in times(120):
        t = Program()
        kind = R.choice(["Variable", "InputArgument", "Argument", "OutputArgument",
                         "InOutArgument", "Result"])
        kw = {}
        if R.random() < 0.4:
            name = R.choice(types[1:])
            kw["datatype"] = t.call(CODEGEN + "DataType", name, "integer", "", "", "", "")
        kw.update(maybe(0.3, dimensions=R.choice([[(0, n)], ((0, 2), (0, 3)), (), 5, None])))
        kw.update(maybe(0.2, precision=8))
        if kind in ("OutputArgument", "InOutArgument"):
            pos = [R.choice([x, n, A]), R.choice([x, r[i]]), R.choice([y + 1, n, I * n])]
        elif kind == "Result":
            pos = [R.choice([x + 1, n, S(2), S.true]), R.choice([y, Symbol("out"), "text"])]
        else:
            pos = [R.choice([x, n, A, "x", 5, x + 1])]
        v = t.call(CODEGEN + kind, *pos, **kw)
        what = R.randrange(4)
        if what == 0:
            t.call("str", v)
        elif what == 1:
            t.method(v, "get_datatype", R.choice(["C", "fortran", "JULIA", "octave", "Rust",
                                                  "python", "basic"]))
        else:
            t.get(v, R.choice(["name", "dimensions", "precision", "expr", "result_var"]))
        t.add("variable")
    for e in [x, n, S(2), Float(2), I, n + 1, n / 2, n ** 2, S.true, x < 1, A, sp.eye(2),
              sp.Matrix([n]), f(n), floor(x), Symbol("t", complex=True), p[i], i, "x"]:
        for kw in [{}, {"complex_allowed": True}]:
            t = Program()
            v = t.call(CODEGEN + "get_default_datatype", e, **kw)
            t.get(v, "cname")
            t.add("datatype")
    for _ in times(90):
        t = Program()
        made = t.call(CODEGEN + "make_routine", "name", body(), language=R.choice(LANGUAGES),
                      **options(single=True))
        if R.random() < 0.6:
            t.call("str", made)
        else:
            t.get(made, "name")
        t.add("routine")
    for _ in times(40):
        t = Program()
        args = [t.call(CODEGEN + "InputArgument", v) for v in R.sample([x, y, z], 2)]
        args.append(t.call(CODEGEN + "OutputArgument", Symbol("a"), Symbol("a"), x + y))
        R.shuffle(args)
        results = [t.call(CODEGEN + "Result", x * y, R.choice(["out", y]))]
        made = t.call(CODEGEN + "Routine", "name", args[:R.choice([1, 3, 3])],
                      results[:R.choice([0, 1])] or [], R.choice([[], [z]]), [])
        t.call("str", made)
        t.add("routine")


# ---------------------------------------------------------------------------
# autowrap

def array_body():
    a, b = MatrixSymbol("a", 3, 1), MatrixSymbol("b", n, m)
    return R.choice([
        indexed(), scalar(1), named("a", scalar(1)), [named("a", scalar(1)), scalar(1)],
        [named("a", x), named("b", x * y)], named("x", x + y),
        Eq(MatrixSymbol("c", 3, 1), 2 * a, evaluate=False), a[0, 0] + x, b[n - 1, 1],
        Eq(r[i], P2[i, j] * p[j], evaluate=False), Eq(MatrixSymbol("c", 1, 3), a.T), matrix(),
    ])


def wrappers():
    keys = {"include_dirs": ["/usr/include/a"], "library_dirs": ["/l"], "libraries": ["m", "b'c"],
            "extra_compile_args": ["-lm"], "extra_link_args": ["-x"],
            "cythonize_options": {"compiler_directives": {"boundscheck": False}}}
    for _ in times(150):
        t = Program()
        kind = R.choice(["CythonCodeWrapper"] * 3 + ["UfuncifyCodeWrapper", "DummyWrapper",
                                                     "F2PyCodeWrapper"])
        generator = "FCodeGen" if kind in ("DummyWrapper", "F2PyCodeWrapper") else R.choice(
            ["CCodeGen", "C99CodeGen", "C89CodeGen"])
        g = t.call(CODEGEN + generator)
        kw = {k: v for k, v in keys.items() if R.random() < 0.3 and
              (kind != "UfuncifyCodeWrapper" and kind != "F2PyCodeWrapper"
               or k != "cythonize_options") and kind != "DummyWrapper"}
        if kind == "F2PyCodeWrapper":
            kw = {}
        kw.update(maybe(0.3, filepath="somewhere"))
        w = t.call(AUTOWRAP + kind, g, **kw)
        count = R.choice([1, 1, 2])
        made = [t.call(CODEGEN + "make_routine", f"name{k}", array_body(), language="C")
                for k in range(count)]
        what = R.randrange(4)
        if what == 0 and kind == "CythonCodeWrapper":
            t.text(w, "dump_pyx", made, "file")
        elif what == 0 and kind == "UfuncifyCodeWrapper":
            t.text(w, "dump_c", made, "file", **maybe(0.5, funcname="whole"))
        elif what == 1 and kind == "UfuncifyCodeWrapper":
            out = t.call("io.StringIO")
            t.method(w, "dump_setup", out)
            t.method(out, "getvalue")
        elif what == 1:
            t.get(w, R.choice(["filename", "module_name", "include_header", "quiet", "filepath"]))
        else:
            main = made if kind == "UfuncifyCodeWrapper" else made[:1]
            helpers = [] if main is made else made[1:]
            t.step("files", w.name, [v.name for v in main], [v.name for v in helpers])
        t.add("wrapper")
    for name in ["cython", "F2PY", "numpy", "Dummy", "x"]:
        t = Program()
        t.call(AUTOWRAP + "_infer_language", name)
        t.add("backend")
        for language in ["C", "c99", "F95", "julia"]:
            t = Program()
            t.call(AUTOWRAP + "_validate_backend_language", name, language)
            t.add("backend")
    # errors before anything is compiled
    for kw in [{"backend": "x"}, {"language": "C"}, {"backend": "cython", "language": "F95"},
               {"args": [x]}, {"args": [y], "backend": "cython"},
               {"backend": "numpy", "language": "C"}]:
        t = Program()
        t.call(AUTOWRAP + "autowrap", x + y, **kw)
        t.add("autowrap")
    for args, e, kw in [((x, y), [], {}), ((x,), x + y, {}), ([x], x, {"backend": "x"}),
                        (sp.symbols("x:32"), x, {}), (x, x, {"language": "F95"})]:
        t = Program()
        t.call(AUTOWRAP + "ufuncify", args, e, **kw)
        t.add("autowrap")


for seed, area in enumerate((whole_files, dumps, parts, common, printers, variables, wrappers, states)):
    R.seed(SEED * 100 + seed)
    area()
if STRESS:
    exprenc.DIFF = pathlib.Path(sys.argv[3])
write("utilcodegen", VECTORS, __doc__.split("\n")[0])
