"""Differential vectors for the printers of C, C++, Fortran, Rust, R, GLSL and JavaScript: their settings and what
their objects do.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_ccode.py [DIR [SEED COUNT]]

Writes oracle/diff/core_ccode.json, replayed by crates/rsympy-core/tests/diff_ccode.rs. One op, `run`: the value of
`f()` (or the class of what it raises), for the `def f():` that the argument is the body of. The names in NAMES are
defined, those of `from sympy import *` and what `builtins` has. Sets are sorted by the `str` of their items.
With DIR, writes many more random combinations there, for a stress run (RSYMPY_DIFF_DIR).
"""

import importlib
import pathlib
import random
import re
import sys
import warnings

import sympy as sp

import exprenc
from exprenc import fresh_state, value, write

PATHS = {
    "C89CodePrinter": "c", "C99CodePrinter": "c", "C11CodePrinter": "c", "CXX98CodePrinter": "cxx",
    "CXX11CodePrinter": "cxx", "CXX17CodePrinter": "cxx", "FCodePrinter": "fortran", "RustCodePrinter": "rust",
    "RCodePrinter": "rcode", "GLSLPrinter": "glsl", "JavascriptCodePrinter": "jscode", "get_math_macros": "c",
    "glsl_code": "glsl", "rcode": "rcode", "jscode": "jscode", "rust_code": "codeprinter", "ccode": "codeprinter",
    "cxxcode": "codeprinter", "fcode": "codeprinter",
}
NAMES = {name: getattr(sp, name) for name in sp.__all__ if hasattr(sp, name)}
NAMES.update({n: getattr(importlib.import_module("sympy.printing." + m), n) for n, m in PATHS.items()})
NAMES.update(x=sp.Symbol("x"), y=sp.Symbol("y"), z=sp.Symbol("z"), r=sp.Symbol("r", real=True),
             n=sp.Symbol("n", integer=True), m=sp.Symbol("m", integer=True), p=sp.Symbol("p", positive=True, integer=True),
             q=sp.Symbol("q", positive=True, integer=True), f=sp.Function("f"), g=sp.Function("g"))

FUNCTIONS = ["ccode", "cxxcode", "fcode", "rust_code", "rcode", "glsl_code", "jscode"]
CLASSES = [n for n in PATHS if n.endswith("Printer")]
SHAPES = """i = Idx('i', 4); j = Idx('j', m); k = Idx('k', 3); A = IndexedBase('A', shape=(4, m)); b = IndexedBase('b')
c = IndexedBase('c', shape=(4, m, 3)); M = MatrixSymbol('M', 2, 3); N = MatrixSymbol('N', 3, 1); """.replace("\n", "; ")

EXPRS = """
x + y; x*y/z; -x/3; sin(x); f(x); f(x, y); g(x) + f(y); Abs(x); Abs(n); Abs(r) + 1; x**2; x**-1; sqrt(x); x**Rational(1, 3)
x**y; x**(y + 1); (x + 1)**-2; 2**x; exp(x); exp(1); pi; pi*x; Catalan*x; EulerGamma + GoldenRatio; oo; -oo; nan; zoo; I; 2 + 3*I
x + 2*I; Float('1.25'); Float('1e-20')*x; Float('1.5', 30); 1.0*x; Rational(2, 7); Rational(-2, 7)*x; Integer(5); Integer(-3)
floor(x); ceiling(x); floor(r) + r; frac(x); sign(x); sign(n); sign(r); Mod(x, y); Mod(n, m); Mod(p, q); Mod(n, 3)*x; Mod(x + 1, 3)
Max(x, y); Max(x, y, z); Min(x, 1, y); Max(x, 1); Min(n, m, 2, x); Max(Min(x, y), z); atan2(x, y); gamma(x); loggamma(x); erf(x)
erfc(x); beta(x, y); zeta(x); Ei(x); log(x); log(2); log(10); log(x)/log(2); log(x, 10); 1/log(2); 2/sqrt(pi); sqrt(2); 1/sqrt(2)
pi/2; pi/4; 2/pi; sinh(x); acoth(x); asech(x); sec(x); cot(x)**2; sinc(x); Heaviside(x); DiracDelta(x); factorial(n); binomial(n, m)
Piecewise((x, x > 0), (y, True)); Piecewise((x, x > 0), (y, x < -1), (1, True)); Piecewise((x, x > 0)); 2*Piecewise((x, x > 0), (y, True))
Piecewise((Piecewise((1, y > 0), (2, True)), x > 0), (3, True)); Piecewise((r, r > 0), (n, Eq(n, 1)), (0, True)); sin(Piecewise((x, x > 0), (y, True)))
ITE(x > 0, y > 1, z > 1); ITE(x > 0, y, z); x < y; Eq(x, y); Ne(x, y); Ge(n, r); Eq(n, 1.5); And(x > 0, y > 0); Or(x > 0, Not(y > 0)); Xor(x > 0, y > 0)
And(x, y, z); Or(x, And(y, z)); Not(x); Xor(x, y); Implies(x, y); Equivalent(x, y); true; false; Nand(x, y)
Tuple(x, y); Tuple(1, 2, 3, 4, 5); Tuple(x); Tuple(x, Tuple(1, 2)); Integral(x, x); Integral(x, (x, 0, 1)); Sum(x, (x, 1, 3)); Derivative(f(x), x)
Derivative(sin(x), x); Limit(x, x, 0); Lambda(x, x + 1); Interval(0, 1); FiniteSet(1, 2); re(x); im(x) + 1; conjugate(x); re(UnevaluatedExpr(r)) + 1
UnevaluatedExpr(x*2)*3; Symbol('if'); Symbol('double') + 1; Symbol('fn') + x; Symbol('X') + x; Symbol('x_1')*Symbol('X_1'); Symbol('x', real=True) + x
Symbol('function')**2; Symbol('in') + Symbol('sizeof') + Symbol('loop'); n*r; n + r; n/m; n**r; r**n; n**2; n**-1; sqrt(n); n**Rational(1, 3); (n + 1)*r
floor(n*r); floor(x + y)**2; exp(n); sin(n + 1); sin(3); sin(Float('2.5')); f(1); f(pi); Max(n, 1.5); Function('sin')(x); Function('foo.bar')(x)
x*y*z*sin(x)*cos(y)*exp(z)*log(x*y*z)*tan(x + y + z)*asin(x*y)*sqrt(x + y); sum(sin(k*x)*y**k for k in range(1, 9))
Matrix([1, 2, 3]); Matrix([[x, y], [z, 1]]); Matrix([[x, y, 1], [z, 1, 2]]); Matrix(5, 5, range(25)); Matrix(1, 5, range(5)); Matrix(5, 1, range(5)); Matrix([[x]])
Matrix(0, 0, []); SparseMatrix([[x, 0], [0, 1]]); ImmutableMatrix([[x, sin(y)]]); eye(2)*x; Identity(2); ZeroMatrix(2, 2)
MatrixSymbol('M', 2, 3)[0, 1]; MatrixSymbol('M', 2, 3)[n, m] + 1; MatrixSymbol('M', 9, 3)[0, 1]; MatrixSymbol('M', 2, 3); MatrixSymbol('M', 3, 3)*MatrixSymbol('N', 3, 1)
MatrixSymbol('M', 2, 2).T; (2*MatrixSymbol('M', 2, 2))[0, 1]; MatrixSymbol('M', n, m)[1, 2]; Matrix([[x, y], [z, 1]]).det(); MatrixSymbol('M', 3, 3) + MatrixSymbol('N', 3, 3)
Subs(f(x), x, 1); besselj(1, x); polygamma(0, x); hyper([1], [2], x); LambertW(x); Order(x); AccumBounds(0, 1); Contains(x, S.Reals); KroneckerDelta(n, m)
Dummy('d') - Dummy('d'); Range(3); Dict({x: 1}); Symbol('a')**Symbol('b')**Symbol('c'); ((-x)**y)*-z; -(x + y)*(z - 1); 1/(x*y); x/(y*z)**2; (x*y)**-1
"""
INDEXED = """
A[i, j]; A[i, 1]; b[i]; b[i + 1] - b[i]; c[i, j, k]; b[n]; A[n, m]; b[i, j]; A[i, j]*b[j]; A[i, j]*b[j] + b[i]; c[i, j, k]*b[j]*b[k]; A[i, j]*A[i, j]
b[i]*b[i]; sin(b[i]); 2*b[i]; b; A[0, 0]; b[i]**2; M[i, 0]; b[Idx('l')]; b[Idx('l', (2, 5))]; A[i, j] + x; (b[i] + 1)*x; M; b[2*i + 1]; Piecewise((b[i], x > 0), (0, True))
"""
TARGETS = ["'s'", "x", "Symbol('x', real=True)", "A[i, j]", "b[i]", "b[j]", "M", "M[0, 1]", "x + 1", "1", "[x, y]", "'M'", "N", "b[n]", "c[i, j, k]", "Symbol('if')"]

COMMON = """
order='none'; order='old'; order='rev-lex'; full_prec=True; full_prec=False; error_on_reserved=True; reserved_word_suffix='_r'; human=False
inline=True; allow_unknown_functions=True; strict=False; strict=True; human=False, strict=True; contract=False; bogus=1; precision=5
human=False, allow_unknown_functions=True; precision=30; inline=True, precision=4; user_functions={'f': 'ff', 'sin': 'my_sin'}
user_functions={'f': [(lambda x: x.is_Symbol, 'fs'), (lambda x: True, 'fa')]}; user_functions={'f': [(lambda *a: len(a) > 1, 'two')]}
user_functions={'f': [(lambda *a: True, lambda *a: '<' + '|'.join(a) + '>')]}; user_functions={'f': [(lambda x: False, lambda x: 'no')]}
user_functions={'Abs': [(lambda x: not x.is_integer, 'fabs'), (lambda x: x.is_integer, 'ABS')], 'Pow': 'power', 'exp': 'EXP'}
user_functions={'Pow': [(lambda b, e: e == 2, lambda b, e: b + '*' + b), (lambda b, e: e != 2, 'pow')]}
user_functions={'Abs': [(lambda p, x=0: True, lambda p, x=0: str(x) + '!')], 'Max': 'mx', 'Min': [(lambda *a: True, 'mn')]}
user_functions={'f': lambda x: 'x'}; user_functions={'f': []}; user_functions={'f': [(lambda x: True,)]}; user_functions={'f': 3}
user_functions={'f': [(lambda x: True, None)]}; user_functions={'f': [(1, 'one')]}; user_functions={'sin': [(lambda x: False, 'a')]}
user_functions={x: 'y'}; user_functions=None; user_functions=[]; user_functions={'f': (('a', 'b'), ('c', 'd'))}
user_functions={'f': [(lambda x: True, 'st1', 1), (lambda x: True, 'st2', 2)]}; user_functions={'f': [(lambda *a: False, 'st1', 1), (lambda *a: len(a) > 1, 'st3', 3), (lambda *a: True, 'st4', 4)]}
user_functions={'floor': 'fl', 'ceiling': 'cl', 'sign': 'sg', 'gamma': 'gm', 'atan2': 'at'}, allow_unknown_functions=True
"""
SETTINGS = {
    "ccode": "standard='c89'; standard='C11'; standard='c90'; standard=1; dereference=[x]; dereference=[x, y], standard='c89'; math_macros={}; "
             "math_macros={x + y: 'XPY', sin(x): 'SX', pi: 'PI'}; dereference={x}; math_macros={}, precision=6; math_macros={pi: 'P'}, inline=True; dereference=(); order='grlex'",
    "cxxcode": "standard='c++98'; standard='C++17'; standard='c++20'; dereference=[x]; math_macros={pi: 'PI'}; standard='c++98', strict=False; standard='c++17', strict=False",
    "fcode": "standard=95; standard=90; standard=2008; standard=66; standard=100; standard='95'; source_format='free'; source_format='free', standard=95; "
             "source_format='other'; name_mangling=False; name_mangling=False, standard=2003, source_format='free'; standard=95, strict=False; name_mangling=0; name_mangling=1",
    "rust_code": "dereference=[x]; inline=True, dereference=[y]; dereference={x, y}",
    "rcode": "dereference=[x]; dereference=(x, y); standard=1",
    "glsl_code": "use_operators=False; use_operators=False, zero=1; use_operators=False, zero=0.0; glsl_types=False; mat_nested=True; mat_transpose=True; mat_nested=True, mat_transpose=True; "
                 "mat_separator=' ;|'; mat_separator=', ', glsl_types=False; array_type='int', glsl_types=False; mat_nested=True, glsl_types=False; "
                 "use_operators=False, user_functions={'add': 'plus', 'mul': [(lambda a: True, lambda a, b: a + '.' + b)], 'pow': [(lambda a: a[1] == '2.0', 'sq'), (lambda a: True, 'pw')]}; "
                 "use_operators=False, strict=False",
    "jscode": "dereference=[x]; standard=1",
}

LISTS = """
[1, 2, 3]; [x, [y, z]]; []; [sin(x), pi]; (x, y); (x, [1, 2]); [x, 'y + 1']; [[1, 2], [3, 4]]; [1, 2, 3, 4, 5]; [f(x)]; [Tuple(1, 2), 3]; (); [x > 0, True]; [Piecewise((x, x > 0), (y, True))]; {x: 1}; 'x + y'; 1.5; 7; True; None
"""
LISTED = """
[1, x], ['s', 't']; Matrix([1, 2]), ['s', 't']; Matrix([[1, 2], [3, 4]]), [[x, y], [z, r]]; Matrix([[1, 2], [3, 4]]), [x, y, z, r]; [x, y], [z]
Matrix([Tuple(1, 2), Tuple(3, 4)]), [[x, y], [z, r]]; Tuple(x, 2), (y, 's'); [Tuple(1, 2), x], [['a', 'b'], 'c']; ImmutableMatrix([1, sin(x)]), ('a', 'b'); x, [y]; [pi, f(x)], ['a', 'b']
[Piecewise((x, x > 0), (y, True)), 1], ['a', 'b']; (1, 2), ['a', 'b']; [], []; [1], [2]; [Matrix([1, 2])], ['s']; [Matrix([1, 2]), x], [MatrixSymbol('M', 2, 1), 's']; [1, 2], 's'; (1, 2), 's'; (1, 2), x; [x], y; [1, [2, x]], x; [x + y, 'z'], Symbol('w')
"""
ATTRIBUTES = """language; standard; reserved_words; printmethod; headers; libraries; macros; _ns; known_functions['sin']; known_functions['exp']; _settings; _default_settings; _lead; mangled_symbols; math_macros[pi]; nothing; used_name; _operators; _relationals; order; _rewriteable_functions['sec']; _level; _context"""
METHODS = """
_print(x + 1); _print(sin(x)); _print(3); _print('text'); _print(pi); _print(f(x)); _print([1, x]); _print((1, x)); _print(None); _print(True); _print(2.5); _print_Symbol(x); _print_Pow(x**2); _print_Pow(1/x); _print_Mul(2*x)
_print_Integer(Integer(3)); _print_Float(Float(1.5)); _print_Rational(Rational(1, 3)); _print_Exp1(E); _print_Pi(pi); _print_Function(sin(x)); _print_nothing(x); _print_ITE(ITE(x > 0, y, z)); _print_Relational(x < y); _print_Max(Max(x, y))
_print_Add(x + y); _print_And(And(x, y)); _print_Not(Not(x)); _print_sign(sign(x)); _print_Infinity(oo); _print_NegativeInfinity(-oo); _print_BooleanTrue(true); _print_NaN(nan); _print_NumberSymbol(pi); _print_Catalan(Catalan)
_print_Piecewise(Piecewise((x, x > 0), (y, True))); _print_int(3); _print_Dummy(Dummy('q', dummy_index=3)); _print_MatrixBase(Matrix([1, 2])); _print_not_supported(x); _print_Mod(Mod(x, y)); _print_Tuple(Tuple(x, y))
_get_comment('hello'); _get_statement('a = 1'); _get_statement('a;'); _rate_index_position(3); _format_code(['a {', 'b', '}']); indent_code('if (x) {\\ny\\n}\\n'); indent_code(['for (', 'a', ')', '', 'b']); indent_code('do i = 1, 2\\nif (a) then\\nx\\nelse\\ny\\nend if\\nend do')
_declare_number_const(pi, Float(3.25)); _can_print('sin'); _can_print('nope'); _can_print('Pow'); parenthesize(x + y, 50); stringify([x + 1, y], ' + '); stringify([x + 1, y], ', ', 100); emptyPrinter(x); _as_ordered_terms(x + y + 1); _print_Derivative(Derivative(f(x), x))
_get_loop_opening_ending([Idx('i', 4), Idx('j', (1, n))]); _traverse_matrix_indices(MatrixSymbol('M', 2, 2)); _get_expression_indices(x, y); _doprint_loops(x, y); _doprint_loops(x); _sort_optimized([], x); _handle_UnevaluatedExpr(re(x)); doprint(x, assign_to='s'); doprint(expr=x); doprint(); doprint(x, y, z)
_wrap_fortran(['C     ' + 'ab '*30]); _wrap_fortran(['      ' + 'x + y*z '*20]); _wrap_fortran(['no', '']); _pad_leading_columns(['!  c', 'x = 1']); _wrap_fortran(['      ' + 'a'*150]); _get_func_suffix(1); _get_literal_suffix(1); _print_math_func(sin(x)); _print_math_func(Max(x, y, z), nest=True); _print_math_func(x, known='kn'); _print_MatrixElement(MatrixSymbol('M', 2, 2)[0, 1])
"""
FANCY = [
    "class P(@):\n    def _print_sin(self, e):\n        return 'S{%s}' % self._print(e.args[0])\nreturn P(#).doprint(sin(x) + 2*sin(sin(y)))",
    "class P(@):\n    def _print_Symbol(self, e):\n        return '$' + super()._print_Symbol(e)\nreturn P(#).doprint(x*y + sin(x), 's')",
    "class P(@):\n    _ns = 'my::'\nreturn P(#).doprint(sin(x) + sqrt(y) + Max(x, y))",
    "class P(@):\n    language = 'Mine'\n    def _print_Integer(self, e):\n        return 'int(%s)' % super()._print_Integer(e)\nreturn [P(#).doprint(x**3 + 2), P(#)._print(Integer(3)), P(#).language]",
    "class P(@):\n    def _print_Rational(self, e):\n        return '%s:%s' % tuple(map(self._print, [Integer(e.p), Integer(e.q)]))\nreturn P(#).doprint(Rational(2, 3)*x + Rational(5, 7))",
    "class P(@):\n    pass\np = P(#)\nreturn [p.doprint(x**2 + pi), isinstance(p, @), type(p).__name__]",
    "class P(@):\n    def _print_Foo(self, e):\n        return 'foo'\nclass Foo(Function):\n    pass\nreturn P(#).doprint(Foo(x) + 1)",
    "class P(@):\n    def _get_statement(self, s):\n        return s + ' !!'\nreturn P(#).doprint(x + 1, 's')",
    "class P(@):\n    def _get_comment(self, s):\n        return '## ' + s\nreturn P({'strict': False}).doprint(f(x))",
    "class P(@):\n    _default_settings = @._default_settings.copy()\nreturn P(#).doprint(sin(x), 'bork')",
    "class P(@):\n    def __init__(self, settings=None):\n        super().__init__(settings or {})\n        self.count = 0\n    def _print_Symbol(self, e):\n        self.count += 1\n        return super()._print_Symbol(e)\np = P()\nreturn [p.doprint(x*y + x), p.count]",
    "class P(@):\n    def _print_Add(self, e, order=None):\n        return ' plus '.join(map(self._print, e.args))\nreturn P(#).doprint(2*(x + y))",
    "class F(Function):\n    def _ccode(self, p, **kw):\n        return 'cf(%s)' % p._print(self.args[0])\n    _cxxcode = _fcode = _rust_code = _rcode = _glsl = _javascript = _ccode\nreturn @(#).doprint(F(x + 1)*2)",
    "p = @(#)\nreturn [p.doprint(x), p.doprint(Symbol('X')), p.doprint(x + Symbol('X') + pi), p._settings['strict']]",
    "p = @(#)\np._not_c = set()\np.extra = 3\nreturn [p._not_c == set(), p.extra, hasattr(p, 'doprint'), hasattr(p, '_print_sin'), hasattr(p, 'zork')]",
    "p = @(#)\nreturn [p.doprint(E + true.args), p.doprint(x)]",
    "p = @({'human': False})\nreturn [p.doprint(pi*x), p.doprint(Catalan + f(x)), p.doprint(x)]",
]


def split(text):
    """The items of a list with `;` between them."""
    parts = [part.strip() for line in text.strip().split("\n") for part in line.split("; ")]
    return [part.rstrip(";") for part in parts if part]


def settings_of(name):
    return split(COMMON) + split(SETTINGS.get(name, "").replace("; use_op", "\nuse_op"))


class Unencodable(Exception):
    pass


def result(v):
    """`exprenc.value`, with a set as the list of its items sorted by `str`."""
    if isinstance(v, (set, frozenset)):
        return {"list": [result(i) for i in sorted(v, key=str)]}
    if isinstance(v, (list, tuple)):
        return {"list" if isinstance(v, list) else "tuple": [result(i) for i in v]}
    if isinstance(v, dict):
        return {"dict": [[result(k), result(i)] for k, i in v.items()]}
    try:
        return value(v)
    except Exception as e:  # noqa: BLE001: exprenc has no form for it
        raise Unencodable from e


def execute(body):
    source = "def f_():\n" + "\n".join("    " + line for line in body.split("\n"))
    names = dict(NAMES)
    exec(source, names)
    return names["f_"]()


VECTORS, SEEN = [], set()


def add(body):
    body = body.replace("; ", "\n")
    if body in SEEN:
        return
    SEEN.add(body)
    vec = {"op": "run", "args": [value(body)]}
    fresh_state()
    try:
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            vec["out"] = result(execute(body))
    except Unencodable:
        return
    except Exception as exc:  # noqa: BLE001: the exception is the answer
        vec["out"] = {"error": type(exc).__name__}
    if " at 0x" in str(vec["out"]) or re.search(r"\bd_\d{4,}", str(vec["out"])):
        return
    VECTORS.append(vec)


def call(name, expr, to=None, setting=""):
    args = [expr] + ([to] if to else []) + ([setting] if setting else [])
    add(f"return {name}({', '.join(args)})")


def as_dict(setting):
    return f"dict({setting})"


def body(rng):
    """One random combination."""
    exprs, indexed = split(EXPRS), split(INDEXED)
    name = rng.choice(FUNCTIONS)
    kind = rng.random()
    setting = rng.choice(settings_of(name)) if rng.random() < 0.7 else ""
    if kind < 0.45:
        expr = rng.choice(exprs)
        if rng.random() < 0.3:
            other = rng.choice(exprs)
            expr = f"{rng.choice(['Tuple({}, {})', 'f({}, {})', 'Max({}, {})', '({}) + ({})', '({})*({})', 'Piecewise(({}, x > 0), ({}, True))']).format(expr, other)}"
        return f"return {name}({', '.join(a for a in (expr, setting) if a)})"
    if kind < 0.65:
        args = [rng.choice(exprs), rng.choice(TARGETS), setting]
        return SHAPES + f"return {name}({', '.join(a for a in args if a)})"
    if kind < 0.9:
        args = [rng.choice(indexed), rng.choice(TARGETS + [""]), setting]
        return SHAPES + f"return {name}({', '.join(a for a in args if a)})"
    args = [rng.choice(split(LISTED)) if rng.random() < 0.6 else rng.choice(split(LISTS)), setting]
    return f"return {name}({', '.join(a for a in args if a)})"


def main():
    if len(sys.argv) > 1:
        exprenc.DIFF = pathlib.Path(sys.argv[1])
        seed, count = (int(a) for a in sys.argv[2:4]) if len(sys.argv) > 2 else (1, 5000)
        rng = random.Random(seed)
        for _ in range(count):
            add(body(rng))
        write("ccode", VECTORS, __doc__.split("\n\n")[0])
        return
    rng = random.Random(3)
    exprs, indexed = split(EXPRS), split(INDEXED)
    functions = [s for s in split(COMMON) if "user_functions" in s]
    for name in FUNCTIONS:
        for s in settings_of(name):
            subject = "f(x) + f(x, y)*sin(x)" if s in functions and rng.random() < 0.5 else rng.choice(exprs)
            call(name, subject, setting=s)
        for s in functions:
            call(name, rng.choice(["f(x)", "f(x)*f(x + 1)"]), setting=s)
        for e in split(LISTS):
            call(name, e)
        for e in split(LISTED):
            call(name, e)
        for e in indexed:
            to = rng.choice(TARGETS[:9])
            add(SHAPES + f"return {name}({e}, {to})")
            add(SHAPES + f"return {name}({e}, {rng.choice(['b[i]', 'A[i, j]', 'x'])}, contract=False)")
    for cls in CLASSES:
        for a in split(ATTRIBUTES):
            add(f"return {cls}().{a}")
        for k in split(METHODS):
            if rng.random() < 0.5:
                add(f"return {cls}().{k}")
        for text in FANCY:
            add(text.replace("@", cls).replace("#", "{}"))
    add("return get_math_macros()")
    add("return C99CodePrinter({'math_macros': {pi: 'PP'}}).doprint(pi + E + 1/pi)")
    add("p = C89CodePrinter()\na = list(p.headers)\np.doprint(true)\nreturn [a, sorted(p.headers), p.libraries]")
    add("p = C99CodePrinter()\np.doprint(sin(x))\nreturn [sorted(p.headers), sorted(p.libraries), p.macros]")
    add("p = CXX11CodePrinter()\np.doprint(Max(x, y))\nreturn [sorted(p.headers), sorted(p.libraries), p.macros]")
    for _ in range(300):
        add(body(rng))
    write("ccode", VECTORS, __doc__.split("\n\n")[0])


if __name__ == "__main__":
    main()
