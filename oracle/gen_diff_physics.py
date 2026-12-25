"""Differential vectors for sympy.physics: short programs over mechanics, vector, control,
quantum and the small packages, with random inputs.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_physics.py

Writes oracle/diff/core_physics.json, replayed by crates/rsympy-core/tests/diff_physics.rs.
Like gen_diff_pyrun.py: one op, `run`, the value of `f()` (or the class of what it raises) for
the `def f():` that the argument is the body of. `names` says what the names in it are: the
path of a class or function, or a value.
"""

import ast
import builtins
import importlib
import json
import random
import signal
import sys
import types
import warnings
from pathlib import Path

import sympy as sp
from sympy.core.function import UndefinedFunction

sys.path.insert(0, str(Path(__file__).parent / "suite"))

from codec import Codec, Unencodable  # noqa: E402
from exprenc import fresh_state, value, write  # noqa: E402
from physics_programs import AREAS  # noqa: E402

COUNT = 60
# what takes SymPy longer (time of the CPU) is left out
SECONDS = 2


class Slow(BaseException):
    pass


def slow(*_):
    raise Slow


def known(modules):
    """What the programs of an area may name: SymPy's names and those of `modules`."""
    names = dict(vars(sp))
    for module in modules:
        importlib.import_module(module)
        m = sys.modules[module]
        public = getattr(m, "__all__", ())
        names.update({k: v for k, v in vars(m).items() if k in public
                      or not k.startswith("_") and getattr(v, "__module__", module) == module
                      and not isinstance(v, types.ModuleType)})
    return names


def used(body, known):
    """What the program's names are, those of Python aside."""
    tree = ast.parse(body)
    load = {n.id for n in ast.walk(tree) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Load)}
    store = {n.id for n in ast.walk(tree) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)}
    store |= {n.arg for n in ast.walk(tree) if isinstance(n, ast.arg)}
    out = {}
    for name in sorted(load - store):
        if name not in known:
            if not hasattr(builtins, name):
                raise NameError(f"{name} in {body}")
            continue
        o = known[name]
        if isinstance(o, type) or callable(o) and hasattr(o, "__qualname__"):
            out[name] = {"path": f"{o.__module__}.{o.__qualname__}", "class": isinstance(o, type)}
        else:
            out[name] = encoded(o)
    return out


def encoded(o):
    """The text of an object as the recorder writes it, which keeps what it is."""
    try:
        return Codec().encode(o)
    except Unencodable:
        return {"str": str(o)}


def show(o):
    """The answer: what is no expression by its text."""
    if type(o) in (list, tuple):  # (a named tuple has a text of its own)
        return {"list" if isinstance(o, list) else "tuple": [show(x) for x in o]}
    if isinstance(o, dict):
        return {"list": [{"list": [show(k), show(v)]} for k, v in o.items()]}
    if isinstance(o, (bool, int, float, str, type(None))):
        return value(o)
    if isinstance(o, (sp.Basic, UndefinedFunction)) and not isinstance(o, sp.MatrixBase):
        text = encoded(o)
        # (New_: with state that its args do not give; and the Dummies have
        # other numbers)
        if "expr" in text and not any(x in text["expr"] for x in ("New_(", "dummy_index")):
            return text
    return {"str": str(o)}


def run(body, known, seconds):
    source = "def f():\n" + "\n".join("    " + line for line in body.split("\n"))
    names = dict(known)
    vec = {"op": "run", "args": [value(body)], "params": {"names": used(body, known)}}
    fresh_state()
    try:
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            exec(source, names)  # noqa: S102
            signal.setitimer(signal.ITIMER_PROF, seconds)
            vec["out"] = show(names["f"]())
    except Slow:
        return None
    except Exception as exc:  # noqa: BLE001: the exception is the answer
        vec["out"] = {"error": type(exc).__name__}
        # (the order of a set, or of the sides of a relation, may change)
        if not any(w in str(exc) for w in ("{", "truth value")):
            vec["params"]["message"] = str(exc)[:200]
    finally:
        signal.setitimer(signal.ITIMER_PROF, 0)
    return vec


def main():
    signal.signal(signal.SIGPROF, slow)
    vectors, seen = [], set()
    # What is kept already may take its time, so that a busy machine drops
    # nothing.
    file = Path(__file__).parent / "diff" / "core_physics.json"
    kept = {v["args"][0]["str"] for v in json.loads(file.read_text())["vectors"]} if file.exists() else set()
    only = sys.argv[1:]
    for name, (modules, programs) in AREAS.items():
        if only and name not in only:
            continue
        rng, names = random.Random(name + "b"), known(modules)
        for program in programs:
            for _ in range(COUNT):
                body = program(rng)
                if body in seen:
                    continue
                seen.add(body)
                v = run(body, names, 60 if body in kept else SECONDS)
                if v is None:
                    print("slow:", body.replace("\n", "; ")[-150:])
                else:
                    vectors.append(v)
    write("physics", vectors, __doc__.split("\n\n")[0].replace("\n", " "))


if __name__ == "__main__":
    main()
