"""Differential vectors for rsympy-core's printers.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_printing.py

Writes oracle/diff/core_printing.json, replayed by
crates/rsympy-core/tests/diff_printing.rs. Covers `sstr`, `sstrrepr`,
`srepr`, `latex`, `multiline_latex`, `translate`, `latex_escape`,
`split_super_sub`, `requires_partial`, `precedence` and
`precedence_traditional`:

- every call SymPy's own test_str.py, test_repr.py, test_latex.py,
  test_precedence.py and test_conventions.py make on what rsympy models:
  the test functions are run with those names replaced by recorders;
- a nesting matrix: each kind of child in each kind of parent, built
  unevaluated, some of them malformed (an Add of a Boolean);
- every setting, with several values each, over a list of expressions the
  settings matter for; every term order over sums and products;
- Python containers, numbers and classes given to the printers.

Settings travel as the vector's second argument, a dict.
"""

import importlib
import re
import sys
import warnings

import sympy as sp
from sympy import (Abs, Add, And, Derivative, Dummy, E, Eq, Float, Function,
                   I, Integer, Integral, Interval, Lambda, Max, Min, Mod, Mul,
                   Ne, Not, O, Or, Piecewise, Pow, Product, Range, Rational,
                   S, Subs, Sum, Symbol, Tuple, Wild, cos, exp, gamma, log,
                   oo, pi, sin, sqrt, symbols, zoo)
from sympy.core.function import FunctionClass, UndefinedFunction, WildFunction
from sympy.core.sorting import default_sort_key
from sympy.core.symbol import Str
from sympy.functions.elementary.miscellaneous import IdentityFunction
from sympy.logic.boolalg import Exclusive, Xnor, as_Boolean
from sympy.printing.conventions import requires_partial, split_super_sub
from sympy.printing.latex import (latex, latex_escape, multiline_latex,
                                  translate)
from sympy.printing.precedence import precedence, precedence_traditional
from sympy.printing.repr import srepr
from sympy.printing.str import sstr, sstrrepr

from exprenc import _raw, dec, enc, value, vector, write
from gen_core_tables import CORE_CLASSES as CLASSES

warnings.simplefilter("ignore", sp.utilities.exceptions.SymPyDeprecationWarning)
MODELLED = {cls for _, cls in CLASSES}


def modelled(o):
    """Whether rsympy's core has every class in `o`."""
    if type(o) is dict:
        return all(modelled(k) and modelled(v) for k, v in o.items())
    if type(o) in (list, tuple, set, frozenset):
        return all(map(modelled, o))
    if isinstance(o, UndefinedFunction):
        return True
    if isinstance(o, FunctionClass):
        return o in MODELLED
    if isinstance(o, sp.Basic):
        if isinstance(o, sp.core.function.AppliedUndef):
            return all(map(modelled, o.args))
        return type(o) in MODELLED and all(map(modelled, o.args))
    return o is None or type(o) in (bool, int, float, str)


def pin_dummies(e):
    """Dummies count from a random start; number them by appearance."""
    seen = {}
    text = re.sub(r"dummy_index=\d+", lambda m: seen.setdefault(
        m.group(), f"dummy_index={1000 + len(seen)}"), enc(e))
    return dec(text) if seen else e


# ---------------------------------------------------------------------------
# calls

PRINTERS = {"sstr": sstr, "sstrrepr": sstrrepr, "srepr": srepr,
            "latex": latex}
HELPERS = {"translate": translate, "latex_escape": latex_escape,
           "split_super_sub": split_super_sub, "precedence": precedence,
           "precedence_traditional": precedence_traditional,
           "requires_partial": requires_partial,
           "multiline_latex": multiline_latex}

VECTORS = []
SEEN = set()


def push(vec):
    key = repr(vec)
    if key not in SEEN:
        SEEN.add(key)
        VECTORS.append(vec)


def prints(op, o, settings=None):
    """One printer call. Sets and classes, which exprenc has no encoding
    for, travel as a tuple and as a name; `kind` says so."""
    settings = settings or {}
    fn = PRINTERS[op]

    def call(o, settings):
        return fn(o, **settings)

    if isinstance(o, (set, frozenset)):
        push(vector(op, [tuple(sorted(o, key=default_sort_key)), settings],
                    lambda o, s: fn(set(o), **s), kind="set"))
    elif isinstance(o, FunctionClass):
        kind = "undef" if isinstance(o, UndefinedFunction) else "class"
        push(vector(op, [o.__name__, settings],
                    lambda _, s: fn(o, **s), kind=kind))
    else:
        push(vector(op, [o, settings], call))


def report(e):
    """All the printers' default output for one expression, in one vector;
    `!TypeError` is an exception."""
    def run(e):
        out = []
        for f in (sstr, latex, srepr, precedence, precedence_traditional):
            try:
                out.append(f(e))
            except Exception as exc:  # noqa: BLE001
                out.append(f"!{type(exc).__name__}")
        return tuple(out)

    push(vector("report", [e], run))


# ---------------------------------------------------------------------------
# SymPy's own tests

def harvest():
    """Runs SymPy's printer tests, recording the calls they make."""
    calls = []

    def recorder(name, fn):
        def wrapped(*args, **kwargs):
            calls.append((name, args, kwargs))
            return fn(*args, **kwargs)
        return wrapped

    patches = {name: recorder(name, fn)
               for name, fn in {**PRINTERS, **HELPERS}.items()}
    for area in ("str", "repr", "latex", "precedence", "conventions"):
        mod = importlib.import_module(f"sympy.printing.tests.test_{area}")
        for name, fn in patches.items():
            if hasattr(mod, name):
                setattr(mod, name, fn)
        if area == "str":
            mod.str = recorder("sstr", str)
        for name in sorted(dir(mod)):
            if name.startswith("test_"):
                try:
                    getattr(mod, name)()
                except Exception:  # noqa: BLE001, S110: expected failures
                    pass
    for name, args, kwargs in calls:
        try:
            if not (args and modelled(args) and modelled(kwargs)):
                continue
            if "method" in kwargs:  # an unknown setting
                continue
            args = [pin_dummies(a) if isinstance(a, sp.Basic) else a
                    for a in args]
            if name in HELPERS:
                if not kwargs:
                    push(vector(name, args, HELPERS[name]))
            else:
                prints(name, args[0], kwargs)
        except (AssertionError, AttributeError, NameError, SyntaxError,
                TypeError):
            # what the encoding cannot hold (local classes, nested sets)
            print("skipped", name, sys.exc_info()[1], file=sys.stderr)
    # (some tests loop over sets)
    VECTORS.sort(key=repr)


# ---------------------------------------------------------------------------
# expressions

x, y, z, t = symbols("x y z t")
A, B = symbols("A B", commutative=False)
n = Symbol("n", integer=True)
xp = Symbol("x", positive=True)
k = Symbol("k", integer=True, positive=True)
i, j = symbols("i j", cls=sp.Idx)
f, g = Function("f"), Function("g")
half = Rational(1, 2)


def raw(cls, *args):
    return _raw(cls)(*[sp.sympify(a) for a in args])


CHILDREN = [
    S.Zero, S.One, S.NegativeOne, Integer(2), Integer(-3), Integer(1000),
    half, Rational(-1, 2), Rational(2, 3), Rational(-5, 7),
    Float("1.5"), Float("-2.5"), Float("1e30"), Float("1e-10"),
    oo, -oo, zoo, S.NaN, I, E, pi, S.EulerGamma, S.GoldenRatio,
    x, y, Symbol("alpha_1"), Symbol("x^2"), Symbol("lamda"), A,
    Dummy("d", dummy_index=7), Wild("w"),
    x + 1, -x - 1, x - y, 2*x, -x, -2*x, x*y, x/y, -x/y, x/2, -3*x/4, 1/x,
    -1/x, x**2, x**-2, sqrt(x), 1/sqrt(x), x**half, x**Rational(2, 3),
    x**Rational(-3, 2), x**y, x**-y, 2**x, exp(x), exp(-x), A*B, A**-1,
    raw(Add, 1, 2), raw(Mul, 1, 2), raw(Mul, 2, 3), raw(Mul, -1, 2),
    raw(Mul, x, 2), raw(Mul, 2, raw(Add, x, 1)), raw(Mul, -1, raw(Add, x, 1)),
    raw(Pow, 2, -1), raw(Pow, 1, -2), raw(Pow, half, -1), raw(Pow, half, -2),
    raw(Pow, raw(Pow, x, 2), 3), raw(Pow, -1, half), raw(Pow, x, 1),
    raw(Mul, x, raw(Pow, raw(Mul, y, y), -1)), raw(Pow, -2, 2),
    I*x, 2*I, 1 + I, I/2,
    f(x), f(x)**2, sin(x), sin(x)**2, log(x), log(x)**2, Abs(x), gamma(x),
    sp.factorial(n), sp.binomial(n, k), sp.conjugate(x), sp.floor(x),
    raw(Mod, x, y), Max(x, y), Min(x, 2), raw(sp.re, x), raw(sp.asin, x),
    raw(sp.DiracDelta, x), raw(sp.KroneckerDelta, i, j), sp.Heaviside(x),
    raw(sp.RisingFactorial, x, k), raw(sp.FallingFactorial, x, k),
    Piecewise((x, x > 0), (1, True)), Lambda(x, x**2),
    Derivative(f(x), x), Derivative(f(x, y), x, y),
    Subs(f(x), x, 1), Integral(x, x), Integral(x, (x, 0, 1)),
    Sum(k, (k, 1, 3)), Product(k, (k, 1, 3)), sp.Limit(x, x, 0), O(x),
    Eq(x, 1), Ne(x, y), x < 1, x >= y, S.true, S.false, And(x > 0, y > 0),
    Or(x > 0, y > 0), Not(And(x > 0, y > 0), evaluate=False),
    Tuple(), Tuple(x), Tuple(x, y), Interval(0, 1), sp.FiniteSet(x, 1),
    S.EmptySet, Range(3), sp.IndexedBase("B")[i], i, sp.AccumBounds(0, 1),
    Str("s"),
]

BINARY = [Add, Mul, Pow, Mod, Max, Eq, Ne, sp.StrictLessThan, And, Or, sp.Xor,
          sp.Implies, sp.Equivalent, sp.binomial, sp.RisingFactorial,
          sp.FallingFactorial, sp.KroneckerDelta, sp.atan2, sp.Union,
          sp.Complement, sp.DiracDelta, sp.Heaviside]
UNARY = [sin, log, exp, Abs, sp.re, sp.sign, sp.conjugate, sp.floor,
         sp.ceiling, sp.factorial, gamma, sp.asin, sp.arg, Not, Tuple,
         sp.FiniteSet]
PARTNERS = [x, Integer(2), S.NegativeOne]


def templates(c):
    """`c` inside the parents that take more than plain arguments."""
    yield raw(Piecewise, raw(sp.functions.elementary.piecewise.ExprCondPair,
                             c, x > 0))
    yield raw(Lambda, Tuple(x), c)
    yield raw(Derivative, c, Tuple(x, 1))
    yield raw(Derivative, c, Tuple(x, 2), Tuple(y, 1))
    yield raw(Subs, c, Tuple(x), Tuple(y))
    yield raw(Subs, x, Tuple(x), Tuple(c))
    yield raw(Integral, c, Tuple(x))
    yield raw(Integral, x, Tuple(x, c, y))
    yield raw(Sum, c, Tuple(k, 1, n))
    yield raw(Product, c, Tuple(k, 1, n), Tuple(n, 0, x))
    yield raw(sp.Limit, c, x, 0, Symbol("+"))
    yield raw(sp.Limit, x, x, c, Symbol("-"))
    yield raw(sp.Order, c, Tuple(x, 0))
    yield raw(sp.Order, x, Tuple(x, c))
    yield raw(Interval, c, x, S.true, S.false)
    yield raw(sp.Indexed, sp.IndexedBase("B"), c)
    yield raw(sp.AccumBounds, c, x)
    yield f(c) if isinstance(c, sp.Expr) else f(x)
    yield raw(Range, c, x, 1)
    # three levels
    yield raw(Pow, raw(Pow, c, 2), -1)
    yield raw(Pow, raw(sin, c), 2)
    yield raw(Pow, raw(Abs, c), -2)
    yield raw(Mul, 2, x, raw(Pow, c, -1))
    yield raw(Mul, -1, c, raw(Pow, y, -2))
    yield raw(Mul, half, c)
    yield raw(Add, x, raw(Mul, -1, c))
    yield raw(Pow, c, half)
    yield raw(Pow, c, Rational(-1, 3))
    yield raw(Pow, c, Rational(2, 3))


def attempt(fn, *args):
    """What `fn` reports, unless the node cannot be built or encoded: the
    unevaluated constructors still look at some arguments."""
    try:
        e = fn(*args)
        enc(e)
    except Exception:  # noqa: BLE001
        return None
    return e


def nesting():
    out = []
    for c in CHILDREN:
        out.append(c)
        for head in UNARY:
            out.append(attempt(raw, head, c))
        for m, head in enumerate(BINARY):
            for p, partner in enumerate(PARTNERS):
                # all partners for the arithmetic heads, one for the rest
                if m < 3 or p == 0:
                    out.append(attempt(raw, head, c, partner))
                    out.append(attempt(raw, head, partner, c))
        it = iter(range(29))
        gen = templates(c)
        for _ in it:
            try:
                e = next(gen)
            except StopIteration:
                break
            except Exception:  # noqa: BLE001
                break
            out.append(e if attempt(lambda e=e: e) is not None else None)
    for e in out:
        if e is not None and modelled(e):
            report(e)


# ---------------------------------------------------------------------------
# settings

ORDERS = [None, "lex", "grlex", "grevlex", "old", "none", "rev-lex",
          "rev-grlex", "rev-grevlex", "nope", "rev-nope"]
SUMS = [
    x + y + x**2 + 1, x**2*y + x*y**2 + x**3 + y**3 + x*y, x - y, -x + 1,
    x**y + x + 2, sin(x) + cos(x) + 1, 1 + I*x + x**2, A*B + B*A + x,
    1/x + x + 1, Float("1.5")*x + x**2, x + sqrt(x), exp(x) + log(x) + pi,
    raw(Add, 1, x, 2), raw(Add, y, x), raw(Add, raw(Add, x, 1), -y),
    2*x*(x + y), 1/(x + y + x**2), (x + 1)*(y + x**2)**2, 3 + sqrt(2),
    f(x) + f(y) + f(1), x**n + x**(n + 1) + 1, x*y*z + x**2*z + y**2*z,
    x - I*y, -x - y, Eq(x + y**2 + 1, y + x**2), raw(Mul, y, x),
    raw(Mul, 2, y, x), raw(Mul, y, 2, x), A*B*x*2, x*sin(x)*2,
]

LATEX_SETTINGS = [
    {"full_prec": True}, {"full_prec": False}, {"full_prec": "auto"},
    {"fold_frac_powers": True},
    {"fold_frac_powers": True, "root_notation": False},
    {"fold_func_brackets": True}, {"fold_short_frac": True},
    {"fold_short_frac": False, "mode": "inline"},
    {"inv_trig_style": "full"}, {"inv_trig_style": "power"},
    {"inv_trig_style": "power", "fold_func_brackets": True},
    {"itex": True}, {"itex": True, "mode": "equation"}, {"ln_notation": True},
    {"long_frac_ratio": 1}, {"long_frac_ratio": 2}, {"long_frac_ratio": 0},
    {"long_frac_ratio": 1.5, "mul_symbol": "dot"},
    {"mode": "inline"}, {"mode": "equation"}, {"mode": "equation*"},
    {"mode": "nope"},
    {"mul_symbol": "ldot"}, {"mul_symbol": "dot"}, {"mul_symbol": "times"},
    {"mul_symbol": ""}, {"mul_symbol": r"\,"}, {"mul_symbol": " * "},
    {"mul_symbol": r"\quad"},
    {"symbol_names": {x: "x_i", y: r"\mathbf{y}^2"}},
    {"root_notation": False}, {"mat_symbol_style": "bold"},
    {"imaginary_unit": None}, {"imaginary_unit": "ri"},
    {"imaginary_unit": "ti"}, {"imaginary_unit": "j"},
    {"imaginary_unit": "rj"}, {"imaginary_unit": "tj"},
    {"imaginary_unit": r"\iota"},
    {"gothic_re_im": True}, {"decimal_separator": "comma"},
    {"decimal_separator": "nope"}, {"parenthesize_super": False},
    {"min": -2, "max": 2}, {"min": 0}, {"max": 0},
    {"diff_operator": "rd"}, {"diff_operator": "td"}, {"diff_operator": "D"},
    {"diff_operator": None}, {"disable_split_super_sub": True},
    {"adjoint_style": "star"}, {"perm_cyclic": False},
]
STR_SETTINGS = [
    {"full_prec": True}, {"full_prec": False}, {"full_prec": "auto"},
    {"sympy_integers": True}, {"abbrev": True}, {"perm_cyclic": False},
    {"min": -2, "max": 2}, {"min": 0}, {"max": 0}, {"dps": 3}, {"dps": 30},
    {"dps": 1, "full_prec": True},
]
WITH_SETTINGS = [
    Float("1.5"), Float("0.1")*x, Float("1e30"), Float("123.456")*x**2,
    Float("-0.0125"), Float("2.0", 30) + x, Float("1.5")*Float("1e-20")*y,
    raw(Mul, Float("2.0"), Float("3.0")), raw(Mul, 2, 3, x), raw(Mul, 2, half),
    raw(Mul, half, raw(Pow, 2, -1)), raw(Mul, 2, raw(Pow, 3, 2)),
    half, -half, x/2, 3*x/4, x**half, x**Rational(2, 3), x**Rational(-1, 3),
    x**Rational(-3, 4), Symbol("x^2")**2, Symbol("x^2")**Rational(3, 2),
    sin(x)**Rational(2, 3), sqrt(sin(x)), raw(Pow, 2, half),
    x/y, (x + 1)/y, 2*x*y/(3*z), (x + y)*(x + z)*sin(x)/y, A*B*A/x, x*y*z/t,
    -x/(y*z), (x + y)/(y*z*t), Integral(x, x)*x/y, exp(x)/y**2, x*y*(x + 1)/z,
    sin(x), sin(x + 1), sin(2*x), sin(x*y)**2, sin(sin(x)), cos(x**2),
    log(x), log(x)**2, log(x)/2, raw(sp.asin, x), raw(sp.asin, x)**2,
    raw(sp.acot, x + 1)**-1, raw(sp.asinh, x), raw(sp.acosh, 2*x)**x,
    raw(sp.atan2, x, y), Function("asec")(x)**2, Function("acsch")(x), f(x)**2,
    Function("f_1^2")(x)**2, Function("foo_bar")(x), Function("omega")(x)**2,
    I, 2*I*x, 1 + I, raw(sp.re, x), raw(sp.im, x + 1), raw(sp.re, x)**2,
    Integral(x, x), Integral(x, (x, 0, 1)), Integral(x, x, y, z, t),
    Integral(x, x, y, z, t, k), Integral(x*y, (x, 1), y), Derivative(f(x), x),
    Derivative(f(x, y), (x, 2), y), Derivative(-f(x), (x, n)),
    Derivative(f(Symbol("x^2")), (Symbol("x^2"), 2)),
    Tuple(x, y), Tuple(Float("1.5"), 2), Tuple(x), sp.FiniteSet(1, x),
    x < y, x > y, x <= y, Eq(x, y), Ne(x, y), Interval(0, Float("1.5")),
    Lambda((x, y), x + y), Symbol("alpha_beta^gamma"), Symbol("a_b_c"),
    Symbol("{x_1}"), Symbol("xhat_dot"), Eq(x, half), O(x**2, (x, oo)),
    Range(1, 10), oo, Piecewise((x, x < 1), (y, True)), Str("a_b"),
    S.EulerGamma, Sum(x**-k, (k, 1, oo)), E**2, 1/E, exp(1/x),
]


def prints_changed(op, e, setting):
    """The call, if the setting changes the output (and for every fourth
    expression whether or not it does, to keep the file small)."""
    def out(**kw):
        try:
            return PRINTERS[op](e, **kw)
        except Exception as exc:  # noqa: BLE001
            return type(exc)

    if WITH_SETTINGS.index(e) % 4 == 0 or out(**setting) != out():
        prints(op, e, setting)


def settings():
    for order in ORDERS:
        for e in SUMS:
            for op in ("sstr", "latex", "srepr"):
                prints(op, e, {"order": order})
    for s in LATEX_SETTINGS:
        for e in WITH_SETTINGS:
            prints_changed("latex", e, s)
    for s in STR_SETTINGS:
        for e in WITH_SETTINGS:
            prints_changed("sstr", e, s)
            if s.keys() <= {"full_prec", "sympy_integers"}:
                prints_changed("sstrrepr", e, s)


# ---------------------------------------------------------------------------
# containers, names and hand-picked cases

OBJECTS = [
    None, True, False, 0, -5, 10**30, 1.5, 1e30, -0.1, 0.0, "a_b", "it's",
    "x%y&{}~^\\", "", [], [x], [x, y**2, 1], (), (x,), (x, (y, "s")), {},
    {x: 1}, {y: x**2, x: [1, half]}, {1: "a", "b": 2}, set(), {x}, {x, y, S(1)},
    [None, True, 2.5], [[x], {y: 1}], ("a", x), frozenset([S(2), S(1)]),
    f, Function("omega"), Function("alpha_1"), Function("foo"),
    Function("f_1^2"), Function("ab_1^2"), sin, gamma, sp.KroneckerDelta,
    sp.DiracDelta, Abs, sp.asin, sp.floor, Max, log, exp, Piecewise,
]

NAMES = [
    "", "x", "x1", "x_1", "x^1", "x_1^2", "x^2_1", "x__1", "x__1_2", "xhat",
    "xhatdot", "xdothat_1", "alpha", "Alpha", "alphahat", "ALPHA", "lamda",
    "lambda", "omega_alpha__beta", "x12y3", "x_12", "x_{12}", "{x}", "hat",
    "bar", "mathring", "xmathring", "aleph", "beth", "Xprime", "xprm", "xbm",
    "xBold", "xcal", "xscr", "xfrak", "xnorm", "xavg", "xabs", "xmag", "xvec",
    "xddddot", "xdddot", "xddot", "xtilde", "xcheck", "xbreve", "xacute",
    "xgrave", "pi", "varpi", "eth", "hbar", "hslash", "mho", "digamma",
    "omicron", "Beta", "Epsilon", "varepsilon", "kappa1", "x_", "_x", "_",
    "^", "^x", "__", "x'", "x'_1", "foo_bar", "a b", "α", "α1", "β_x", "é2",
    "x\n", "1", "12", "1x", "x²", "x٣", "Γhat", "$x$", "a&b", "50%",
    "a\\b", "~", "x_alphahat^2dot",
]

FUNCTION_NAMES = [
    "f", "g1", "foo", "sin", "asin", "acosh", "arcsin", "ar", "log", "ln",
    "det", "gcd", "alpha", "Gamma", "f_1", "f^1", "foo_1", "foo^1_2", "f%",
    "f%s", "%%", "f%d", "", "_f", "Add", "Mul", "Abs", "re", "exp", "xhat",
    "theta_1", "α", "a_b",
]

EXTRA = [
    WildFunction("F"), Dummy("x_1", dummy_index=3),
    Symbol("x", real=True), Symbol("x", integer=True, positive=True),
    Symbol("it's"), Symbol('a"b\'c'), Symbol("a\nb"),
    Wild("w", integer=True),  Rational(1, Integer(10)**40), Float("1.5", 50), Float("0.1", 5),
    Float("inf"), Float("1e1000"), Float("123456789012345678901234567890"),
    Range(0), Range(1), Range(4), Range(5), Range(1, 20, 3), Range(10, 0, -1),
    Range(oo), Range(-oo, 3), Range(-oo, oo), Range(oo, 0, -1),
    Range(1, oo, 2), Range(oo, -oo, -1), Range(3, -oo, -2),
    raw(Range, 0, n, 1), raw(Range, n, n + 2, 1), raw(Range, n, n + 10, 1),
    raw(Range, n, 10, 1), raw(Range, 0, n, 2), raw(Range, 0, k, 1),
    raw(Range, x, y, 1), raw(Range, n, n, 1), raw(Range, n, oo, 1),
    raw(Range, -oo, n, 1), raw(Range, 0, 5, 2), raw(Range, 5, 0, 1),
    Interval(0, 1, True, True), Interval.open(0, x), Interval.Ropen(-oo, 1),
    raw(Interval, x, x, S.false, S.false), sp.Union(Interval(0, 1), {3}),
    sp.Union(Interval(0, 1), Interval(2, 3)),
    raw(sp.Intersection, Interval(0, x), sp.FiniteSet(y)),
    raw(sp.Complement, Interval(0, 1), sp.Union(sp.FiniteSet(x),
                                                Interval(2, 3))),
    sp.Idx("i", 3), sp.Idx("i", (1, n)), sp.Idx("i_1"), sp.Idx(n, oo),
    sp.IndexedBase("A"), sp.IndexedBase("A", (n, n)), sp.IndexedBase("A")[i, j],
    sp.IndexedBase("A")[i, j]**2, sp.IndexedBase("A_1")[i + 1],
    raw(sp.Implies, x, y), raw(Not, raw(sp.Implies, x, y)),
    raw(Not, raw(sp.Equivalent, x, y)), raw(Not, raw(And, x, y)), Not(x),
    raw(sp.ITE, x, y, z), raw(sp.Nand, x, y), raw(sp.Nor, x, y),
    raw(Xnor, x, y),
    raw(Exclusive, x, y, z), raw(Not, x > 1), And(x, Or(y, z)),
    O(1), O(x, y), O(x*y), O(x, (x, oo)), O(x + y, (x, oo), (y, oo)),
    raw(sp.Order, x), raw(Piecewise), raw(And), raw(sin), raw(Tuple), f(),
    raw(sp.Limit, x, x, 0, Symbol("+-")), sp.Limit(x + 1, x, oo),
    sp.Limit(2*x, x, 0, "-"), Lambda((), x), Lambda(((x, y), z), x),
    Lambda(x, x), raw(IdentityFunction),
    Subs(f(x, y), (x, y), (1, 2)), Sum(x, (x, 1, 2), (y, 1, 2)),
    raw(Sum, x, Tuple(x)), raw(Product, x + 1, Tuple(x, 1, 2)),
    raw(Integral, x), raw(Derivative, x), raw(sp.Heaviside, x, half),
    raw(sp.Heaviside, x, 1), raw(sp.Heaviside, x, 1)**2,
    raw(sp.DiracDelta, x, 0), raw(sp.DiracDelta, x, 1),
    raw(sp.DiracDelta, x, 1)**2, raw(sp.KroneckerDelta, x, y + 1)**2,
    raw(Pow, raw(Lambda, Tuple(x), x), 2),
    raw(Pow, Piecewise((x, x > 0), (1, True)), 2),
    # latex() never returns for these
    raw(Pow, raw(Pow, 1, x), -2), raw(Pow, raw(Mul, 1, 1), -2),
    raw(Pow, raw(Mul, -1, -1), -2), raw(Pow, raw(Pow, 1, n), -1),
    # malformed sums and products
    raw(Add, x, S.true), raw(Add, x > 1, x), raw(Mul, x, S.true),
    raw(Mul, 2, x > 1), raw(Mul, x, Tuple(x)), raw(Add, Tuple(x), 1),
    raw(Mul, S.false, S.true), raw(Pow, S.true, 2), raw(Pow, x, S.false),
    raw(Add, Interval(0, 1), x), raw(Mul, Str("a"), x), raw(Add, Str("a"), x),
    raw(sin, raw(Add, x, S.true)), Tuple(raw(Mul, x, S.false)),
]


def misc():
    for o in OBJECTS:
        for op in ("sstr", "sstrrepr", "srepr", "latex"):
            # srepr prints sets in hash order
            if not (op == "srepr" and isinstance(o, (set, frozenset))
                    and len(o) > 1):
                prints(op, o)
        prints("latex", o, {"decimal_separator": "comma"})
        prints("sstr", o, {"sympy_integers": True})
    for name in NAMES:
        for op in ("translate", "latex_escape", "split_super_sub"):
            push(vector(op, [name], HELPERS[op]))
        if name:
            report(Symbol(name))
            report(Symbol(name)**2)
    for name in FUNCTION_NAMES:
        fn = Function(name)
        for e in (fn(x), fn(x)**2, fn(x, y + 1)**-1, 2*fn(x), fn()):
            report(e)
        prints("latex", fn)
        prints("latex", fn(x), {"fold_func_brackets": True})
        prints("latex", fn(x)**2, {"inv_trig_style": "power"})
    for e in EXTRA:
        report(e)
        prints("latex", e, {"mode": "inline"})
        prints("latex", e, {"decimal_separator": "comma"})
        push(vector("requires_partial", [e], requires_partial))
    for e in SUMS + WITH_SETTINGS:
        report(e)
        for env in ("align*", "eqnarray", "IEEEeqnarray", "nope"):
            if e in SUMS:
                for terms, dots in ((1, False), (2, True)):
                    push(vector("multiline_latex", [x, e, terms, env, dots],
                                multiline_latex))


def malformed():
    """as_Boolean prints what it rejects, and printing can fail first."""
    terms = [x, S.true, x > 0, Tuple(x), Str("s"), Interval(0, 1), half]
    exprs = [raw(cls, a, b) for cls in (Add, Mul) for a in terms
             for b in terms]
    exprs += [raw(sin, e) for e in exprs[::3]] + [Tuple(e) for e in exprs[::5]]
    for e in exprs + terms:
        push(vector("as_Boolean", [e], as_Boolean))
        report(e)


def main():
    harvest()
    nesting()
    settings()
    misc()
    malformed()
    write("printing", VECTORS, __doc__.splitlines()[0])


if __name__ == "__main__":
    main()
