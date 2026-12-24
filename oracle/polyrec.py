"""Records SymPy's answers to the calls that `rsympy_core::polyhooks` stands
for, so the code around them can be tested before `sympy.polys` is ported.

    with recording(answers):
        out = trigsimp(e)

adds every such call made meanwhile to the dict `answers`, whose
`to_json(answers)` form is what `common::load_answers` reads on the Rust side
and `polyhooks::with_answers` installs. Keys are the arguments' encodings with
their Dummies numbered in order of appearance, so they do not depend on the
Dummy count. The functions are replaced by name in the modules of
`sympy.simplify` (and in `EXTRA`) that imported them.
"""

import contextlib
import functools
import re
import sys

from sympy.core.sympify import sympify
from sympy.polys import polytools, rationaltools
from sympy.polys.numberfields import minimal_polynomial
from sympy.polys.numberfields.minpoly import _minimal_polynomial_sq
from sympy.polys.partfrac import apart
from sympy.simplify.gammasimp import _gammasimp, gammasimp
from sympy.simplify.hyperexpand import hyperexpand
from sympy.solvers.solvers import solve

from exprenc import enc


class Hook:
    """What a hook stands for: the function, the keywords it is always
    called with (other calls are not recorded), its answer as a list, and the
    exceptions that are an answer without items."""

    def __init__(self, function, keywords=None, answer=lambda out: [out],
                 nothing=()):
        self.function = function
        self.keywords = keywords or {}
        self.answer = answer
        self.nothing = nothing


# by the hook's name
HOOKS = {
    "cancel": Hook(polytools.cancel),
    "factor": Hook(polytools.factor),
    "gcd": Hook(polytools.gcd),
    "lcm": Hook(polytools.lcm),
    "together": Hook(rationaltools.together),
    "apart": Hook(apart),
    "gammasimp": Hook(gammasimp),
    "_gammasimp": Hook(_gammasimp, {"as_comb": True}),
    "hyperexpand": Hook(hyperexpand),
    "reduced": Hook(polytools.reduced, {"field": True, "expand": False},
                    lambda out: [*out[0], out[1]], ("ComputationFailed",)),
    "minimal_polynomial_is_symbol": Hook(
        minimal_polynomial, {}, lambda out: [str(out.is_Symbol)],
        ("NotAlgebraic", "NotImplementedError")),
    "minimal_polynomial_sq": Hook(
        _minimal_polynomial_sq, {},
        lambda out: [] if out is None else [out]),
    "solve": Hook(solve, {"simplify": False}, list),
    "solve_default": Hook(solve, {}, list),
}

# modules outside sympy.simplify whose polys calls are hooks too (the polys
# modules themselves for the imports inside functions)
EXTRA = {"sympy.polys", "sympy.polys.polytools", "sympy.polys.rationaltools",
         "sympy.polys.partfrac", "sympy.polys.numberfields",
         "sympy.solvers", "sympy.solvers.solvers", "sympy.core.exprtools",
         "sympy.series.limits", "sympy.series.gruntz", "sympy.series.order",
         "sympy.series.formal", "sympy.series.sequences",
         "sympy.series.limitseq", "sympy.calculus.util"}

_INDEX = re.compile(r"(dummy_index=|'Dummy_)(\d+)")


class Numbering:
    """The numbers in `dummy_index=<n>` and in the automatic names
    `'Dummy_<n>'` replaced by 0, 1, ... in order of appearance."""

    def __init__(self):
        self.seen = {}

    def __call__(self, text):
        def sub(m):
            return m[1] + str(self.seen.setdefault(m[2], len(self.seen)))
        return _INDEX.sub(sub, text)


def record(answers, name, args, extra, out):
    """Adds one call: `args` and `out` are expressions, `extra` is text.
    (An answer in the form of text is encoded by the caller.)"""
    number = Numbering()
    key = number(" | ".join([enc(a) for a in args] + list(extra)))
    known = len(number.seen)
    answer = [number(o if isinstance(o, str) else enc(o)) for o in out]
    if len(number.seen) > known:
        raise AssertionError(f"{name} made a Dummy: {key}")
    old = answers.setdefault((name, key), answer)
    if old != answer:
        raise AssertionError(f"{name}({key}) gave {old} and {answer}")


_depth = 0


@contextlib.contextmanager
def nested():
    """Calls made inside are part of a recorded one: they are not recorded."""
    global _depth
    _depth += 1
    try:
        yield _depth == 1
    finally:
        _depth -= 1


def _wrap(answers, hooks):
    """The function that `hooks`, (name, Hook) pairs, stand for."""
    f = hooks[0][1].function

    @functools.wraps(f)
    def g(*args, **kwargs):
        with nested() as outermost:
            name, hook = next(
                (h for h in hooks if kwargs == h[1].keywords), hooks[0])
            wanted = outermost and kwargs == hook.keywords
            given = []
            for a in args if wanted else ():
                given.extend(map(sympify, a if isinstance(a, list) else [a]))
            try:
                out = f(*args, **kwargs)
            except Exception as exc:
                error = type(exc).__name__
                if wanted:
                    record(answers, name, given, [],
                           [] if error in hook.nothing else [f"!{error}"])
                raise
            if wanted:
                record(answers, name, given, [], hook.answer(out))
            return out
    return g


@contextlib.contextmanager
def recording(answers):
    saved = []
    by_function = {}
    for name, hook in HOOKS.items():
        by_function.setdefault(id(hook.function), []).append((name, hook))
    wrapped = {key: _wrap(answers, hooks)
               for key, hooks in by_function.items()}
    for modname, mod in list(sys.modules.items()):
        # (sympy.simplify.simplify.cancel is the same object as polys')
        if not (modname.startswith("sympy.simplify.") or modname in EXTRA):
            continue
        for attr, v in list(vars(mod).items()):
            if id(v) in wrapped:
                saved.append((mod, attr, v))
                setattr(mod, attr, wrapped[id(v)])
    try:
        yield
    finally:
        for mod, attr, v in saved:
            setattr(mod, attr, v)


def to_json(answers):
    return [[name, key, out] for (name, key), out in sorted(answers.items())]
