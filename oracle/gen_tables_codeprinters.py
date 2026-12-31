"""Generate the tables rsympy-core's code printers dispatch on, from the
pinned SymPy.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python .venv/bin/python oracle/gen_tables_codeprinters.py

Writes crates/rsympy-core/src/generated_codeprinters.rs:

- `PRINT_NAMES`: for every class in oracle/gen_core_tables.py's CLASSES (the
  `ClassId` order), the class names whose `_print_<name>` method
  `Printer._print` looks for, in its order;
- `MODULES`: the module of each class;
- `PRINTERS`: for every code printer its methods (the name after `_print_`,
  and the `__qualname__` of the function it is bound to), default settings,
  known functions and constants, reserved words, operators and the
  functions it can rewrite;
- the name tables of the NumExpr, TensorFlow and PyTorch printers.

CI regenerates the file and fails if it differs from what is committed.
"""

import importlib
import pathlib
import subprocess
import sys

import sympy as sp
from sympy import Rational
from sympy.core.function import AppliedUndef, Function, UndefinedFunction
from sympy.core.numbers import equal_valued
from sympy.external.gmpy import GROUND_TYPES
from sympy.printing.codeprinter import CodePrinter
from pack import Pool
from gen_core_tables import CLASSES, CORE_CLASSES
from gen_tables_compare import rust_str

assert sp.__version__ == "1.14.0", sp.__version__
assert GROUND_TYPES == "python", "set SYMPY_GROUND_TYPES=python"

OUT = (pathlib.Path(__file__).parent.parent / "crates" / "rsympy-core" / "src"
       / "generated_codeprinters.rs")

# `sympy.printing` has functions with the names of some of these modules.
(c, cxx, fortran, glsl, jscode, julia, lambdarepr, maple, mathematica, numpy,
 octave, pycode, pytorch, rcode, rust, tensorflow) = [
    importlib.import_module(f"sympy.printing.{m}") for m in
    ("c", "cxx", "fortran", "glsl", "jscode", "julia", "lambdarepr", "maple",
     "mathematica", "numpy", "octave", "pycode", "pytorch", "rcode", "rust",
     "tensorflow")]

PRINTERS = [
    c.C89CodePrinter, c.C99CodePrinter, c.C11CodePrinter,
    cxx.CXX98CodePrinter, cxx.CXX11CodePrinter, cxx.CXX17CodePrinter,
    pycode.PythonCodePrinter, pycode.CmathPrinter, pycode.MpmathPrinter,
    pycode.SymPyPrinter,
    numpy.NumPyPrinter, numpy.SciPyPrinter, numpy.CuPyPrinter,
    numpy.JaxPrinter,
    lambdarepr.LambdaPrinter, lambdarepr.NumExprPrinter,
    lambdarepr.IntervalPrinter,
    tensorflow.TensorflowPrinter, pytorch.TorchPrinter,
    fortran.FCodePrinter, julia.JuliaCodePrinter, octave.OctaveCodePrinter,
    mathematica.MCodePrinter, maple.MapleCodePrinter,
    jscode.JavascriptCodePrinter, rust.RustCodePrinter, rcode.RCodePrinter,
    glsl.GLSLPrinter,
    # (the base class itself, which the tests use as a printer)
    CodePrinter,
]

python_printer = importlib.import_module("sympy.printing.python")

# The conditions of `known_functions`, with what Rust calls them.
CONDITIONS = {
    "Always": [lambda *x: True],
    "One": [lambda x: True, lambda exp: True],
    "Integer": [lambda x: x.is_integer],
    "NotInteger": [lambda x: not x.is_integer],
    "ExpIsMinusOne": [lambda base, exp: equal_valued(exp, -1)],
    "ExpIsHalf": [lambda base, exp: equal_valued(exp, 0.5)],
    "ExpIsMinusHalf": [lambda base, exp: equal_valued(exp, -0.5)],
    "ExpIsThird": [lambda base, exp: exp == Rational(1, 3)],
    "BaseIsTwo": [lambda base, exp: equal_valued(base, 2)],
    "ExpInteger": [lambda base, exp: exp.is_integer],
    "ExpNotInteger": [lambda base, exp: not exp.is_integer],
}


def condition(f):
    def key(f):
        code = f.__code__
        return (code.co_code, code.co_names, code.co_consts,
                code.co_varnames, code.co_flags & 4)
    names = [n for n, fs in CONDITIONS.items() if key(f) in map(key, fs)]
    assert len(names) == 1, f.__code__
    return names[0]


CORE = {cls for _, cls in CORE_CLASSES}


def print_names(cls):
    """The classes `Printer._print` goes through for an instance of `cls`."""
    for p in PRINTERS:
        # A class printing itself for a code printer would need more. (Those
        # of the areas do that in `parsing/areas.rs`, and the `_sympystr` that
        # `CodePrinter` itself asks for `CodePrinter::dispatch` looks at.)
        assert p is CodePrinter or cls not in CORE or not hasattr(cls, p().printmethod), (cls, p)
    classes = cls.__mro__
    if AppliedUndef in classes:
        classes = classes[classes.index(AppliedUndef):]
    if UndefinedFunction in classes:
        classes = classes[classes.index(UndefinedFunction):]
    if Function in classes:
        i = classes.index(Function)
        classes = tuple(c for c in classes[:i] if
                        c.__name__ == classes[0].__name__ or
                        c.__name__.endswith("Base")) + classes[i:]
    return [c.__name__ for c in classes]


def known(k, v):
    if isinstance(v, str):
        return f"({rust_str(k)}, Known::Name({rust_str(v)}))"
    entries = ", ".join(
        f"(Cond::{condition(e[0])}, {rust_str(e[1])}, {e[2] if len(e) == 3 else 0})"
        for e in v)
    return f"({rust_str(k)}, Known::Conds(&[{entries}]))"


def setting(v):
    if v is None:
        return "Setting::None"
    if v is True or v is False:
        return f"Setting::Bool({str(v).lower()})"
    if isinstance(v, int):
        return f"Setting::Int({v})"
    if isinstance(v, str):
        return f"Setting::Str({rust_str(v)})"
    assert v in ({}, set()), v
    return "Setting::Dict" if v == {} else "Setting::Set"


def main():
    out = ["// @generated by oracle/gen_tables_codeprinters.py from SymPy 1.14.0. Do not edit.", ""]
    out.append("use crate::generated::NUM_CLASSES;")
    out.append("use crate::names::{Pool, Span};")
    out.append("use crate::printing::codeprinter::{Cond, Known, PrinterInfo, Setting};")
    out.append("")
    out.append("/// The class names `Printer._print` goes through, by `ClassId`.")
    pool = Pool([""])
    out.append("pub(crate) static PRINT_NAMES: [Span; NUM_CLASSES] = [")
    for _, cls in CLASSES:
        out.append(f"    {pool.texts(print_names(cls))},")
    out.append("];")
    out.append("")

    out.append("/// `cls.__module__`, by `ClassId`.")
    out.append("pub(crate) static MODULES: [u16; NUM_CLASSES] = [")
    out.extend(f"    {pool.name(cls.__module__ or '')}," for _, cls in CLASSES)
    out.append("];")
    out.append("")
    out.extend(pool.rust())

    printer = python_printer.PythonPrinter()  # (which adds methods to its class)
    methods = {m[len("_print_"):]: getattr(type(printer), m).__qualname__
               for m in dir(type(printer)) if m.startswith("_print_")}
    out.append("/// The `_print_*` methods of `sympy.printing.python.PythonPrinter`.")
    out.append("pub(crate) static PYTHON_PRINTER_METHODS: &[(&str, &str)] = &[")
    out.extend(f"    ({rust_str(k)}, {rust_str(v)})," for k, v in sorted(methods.items()))
    out.append("];")
    out.append("")

    # hasattr(sympy, name), before anything imports more of its packages
    names = subprocess.run([sys.executable, "-c", "import sympy; print(*dir(sympy))"],
                           check=True, capture_output=True, text=True).stdout.split()
    out.append("/// `dir(sympy)`.")
    out.append("pub(crate) static SYMPY_ATTRIBUTES: &[&str] = &[")
    out.extend(f"    {rust_str(n)}," for n in sorted(names))
    out.append("];")
    out.append("")

    tables = {}

    def table(name, ty, items):
        """A constant with these items; one constant for equal tables."""
        items = tuple(items)
        key = (ty, items)
        if key not in tables:
            tables[key] = name
            out.append(f"static {name}: &[{ty}] = &[")
            out.extend(f"    {i}," for i in items)
            out.append("];")
            out.append("")
        return tables[key]

    pair = "(&str, &str)"

    def pairs(d):
        return [f"({rust_str(k)}, {rust_str(v)})" for k, v in d.items()]

    def rust_bool(b):
        return "true" if b else "false"

    def takes_none(cls):
        """Whether `cls(None)` works."""
        try:
            cls(None)
        except AttributeError:
            return False
        return True

    infos = []
    for cls in PRINTERS:
        p = cls()
        name = cls.__name__
        upper = name.upper()
        methods = {}
        for a in dir(cls):
            f = getattr(cls, a)
            # A method set to None is as good as missing
            if a.startswith("_print_") and f is not None:
                methods[a.removeprefix("_print_")] = f.__qualname__
        infos.append(f"""PrinterInfo {{
            name: {rust_str(name)},
            language: {rust_str(getattr(p, 'language', ''))},
            printmethod: {rust_str(p.printmethod)},
            standard: {rust_str(p.standard if isinstance(getattr(p, 'standard', None), str) else '')},
            module: {rust_str(getattr(cls, '_module', ''))},
            ns: {rust_str(getattr(cls, '_ns', ''))},
            methods: {table(upper + '_METHODS', pair, pairs(dict(sorted(methods.items()))))},
            takes_none: {rust_bool(takes_none(cls))},
            settings: {table(upper + '_SETTINGS', '(&str, Setting)',
                             [f'({rust_str(k)}, {setting(v)})'
                              for k, v in cls._default_settings.items()])},
            known_functions: {table(upper + '_FUNCTIONS', '(&str, Known)',
                                    [known(k, v) for k, v in getattr(p, 'known_functions', {}).items()])},
            known_constants: {table(upper + '_CONSTANTS', pair,
                                    pairs(getattr(p, 'known_constants', {})))},
            reserved_words: {table(upper + '_RESERVED', '&str',
                                   map(rust_str, sorted(p.reserved_words)))},
            operators: {table(upper + '_OPERATORS', pair, pairs(cls._operators))},
            rewriteable: {table(upper + '_REWRITEABLE', '(&str, &str, &[&str])',
                                [f"({rust_str(k)}, {rust_str(f)}, &[{', '.join(map(rust_str, r))}])"
                                 for k, (f, r) in cls._rewriteable_functions.items()])},
        }}""")
    out.append("pub(crate) static PRINTERS: &[PrinterInfo] = &[")
    out.extend(f"    {i}," for i in infos)
    out.append("];")
    out.append("")
    table("NUMEXPR_FUNCTIONS", pair, pairs(lambdarepr.NumExprPrinter._numexpr_functions))
    for cls, name in ((tensorflow.TensorflowPrinter, "TENSORFLOW_MAPPING"),
                      (pytorch.TorchPrinter, "TORCH_MAPPING")):
        table(name, pair, pairs({k.__name__: v for k, v in cls.mapping.items()}))
    text = "\n".join(out)
    for n in ("NUMEXPR_FUNCTIONS", "TENSORFLOW_MAPPING", "TORCH_MAPPING"):
        text = text.replace(f"static {n}", f"pub(crate) static {n}")
    OUT.write_text(text)
    subprocess.run(["rustfmt", "--edition", "2024", str(OUT)], check=True)
    print(f"wrote {OUT}")


if __name__ == "__main__":
    main()
