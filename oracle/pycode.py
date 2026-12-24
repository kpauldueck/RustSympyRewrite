"""Differential vectors that are pieces of Python (no generator itself; see
gen_diff_pyobj.py). Every vector is:

- op `eval`, one argument: `code`, evaluated by `parse_expr(code, names,
  transformations=())`;
- the parameter `use` (name -> module.qualname) gives the names that
  `from sympy import *` lacks, and `let` ([name, code] pairs) makes more.

What `value` cannot encode is recorded as its `str()`.
"""

import importlib
import random

import sympy as sp
from sympy.parsing.sympy_parser import parse_expr

from exprenc import enc, fresh_state, value

NAMES = {n: sp.Symbol(n) for n in "xyzabct"}


class Pool:
    """Random choices."""

    def __init__(self, seed):
        self.rng = random.Random(seed)

    def pick(self, items):
        return items[self.rng.randrange(len(items))]

    def chance(self, p):
        return self.rng.random() < p

    def int(self, size=6):
        n = self.rng.randint(1, size)
        return -n if self.chance(0.45) else n


def resolve(path):
    module, name = path.rsplit(".", 1)
    return getattr(importlib.import_module(module), name)


def result(v):
    """`value(v)`, with the `str()` of what that cannot encode."""
    if isinstance(v, tuple):
        return {"tuple": [result(x) for x in v]}
    if isinstance(v, list):
        return {"list": [result(x) for x in v]}
    if v is None or isinstance(v, (bool, int, str)):
        return value(v)
    if isinstance(v, sp.Basic) and not v.has(sp.polys.polytools.Poly, sp.RootSum, sp.CRootOf, sp.Dummy):
        return {"expr": enc(v)}
    if isinstance(v, (set, frozenset)):
        return {"str": "set " + "; ".join(sorted(map(str, v)))}
    return {"str": str(v)}


def run(code, params):
    names = {**NAMES, **{n: resolve(p) for n, p in params.get("use", {}).items()}}
    for name, text in params.get("let", []):
        names[name] = parse_expr(text, names, transformations=())
    return result(parse_expr(code, names, transformations=()))


def vectors(families, seed, scale):
    """What the code that each of the `families` (function, count) makes gives."""
    p = Pool(seed)
    out, seen = [], set()
    for family, count in families:
        for _ in range(max(1, int(count * scale))):
            for made in family(p):
                code, params = made if isinstance(made, tuple) else (made, {})
                key = code + str(params)
                if key in seen:
                    continue
                seen.add(key)
                fresh_state()
                sp.CRootOf.clear_cache()
                try:
                    answer = run(code, params)
                except Exception as exc:  # noqa: BLE001: the exception is the answer
                    answer = {"error": type(exc).__name__}
                vec = {"op": "eval", "args": [value(code)]}
                if params:
                    vec["params"] = params
                vec["out"] = answer
                out.append(vec)
    return out
