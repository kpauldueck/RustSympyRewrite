"""Generate the table of what `import` finds.

Run with the oracle Python (see gen_core_tables.py):

    python oracle/gen_tables_modules.py

Writes crates/rsympy-core/src/parsing/generated_modules.txt: for each module of
SymPy and some of Python's own, its names. A line `[sympy.core.add]` begins a
module and `*` lists its `__all__`; the names follow:

    name            the function `sympy.core.add.name`
    name.           the class `sympy.core.add.name`
    name=PATH       the function at this path; `name.=PATH`, the class
    name$other      `other` of `from sympy import *` (`name$` for `name$name`)
    name@MODULE     a module
    name%PLACE      the object that is the constant at this place
    name?           what this table has not

generated_modules.rs, beside it, says where the lines of each module are: to
look for them cost the first call of each process 0.5 ms.

One line is for each constant: `name:` and Python code for a number, a string, a
`Symbol` or a list, tuple, set or dict; or `name~` and what `suite/codec.py`
writes for an object.
"""

import ast
import contextlib
import importlib
import io
import keyword
import pathlib
import pkgutil
import random
import re
import types
import warnings

import sympy
import antlr_runtime  # noqa: F401
import docs_examples
from sympy.physics.units.dimensions import Dimension

OUT = pathlib.Path(__file__).resolve().parent.parent / "crates/rsympy-core/src/parsing/generated_modules.txt"
OTHERS = ("abc", "bisect", "cmath", "collections", "collections.abc", "contextlib", "copy", "dataclasses", "decimal", "enum", "fnmatch", "fractions",
          "functools", "heapq", "io", "itertools", "keyword", "math", "mpmath", "mpmath.libmp", "mpmath.libmp.libmpf", "numbers", "operator", "random", "re",
          "string", "textwrap", "typing", "warnings")
# (longer ones are tables of an algorithm)
LONGEST, LONGEST_CODE = 20000, 4000


def modules():
    yield sympy
    for m in pkgutil.walk_packages(sympy.__path__, "sympy."):
        if not any(p in m.name for p in (".tests", ".benchmarks", "conftest", ".runtests_pytest")):
            with contextlib.suppress(ImportError, AttributeError):
                yield importlib.import_module(m.name)
    yield from map(importlib.import_module, OTHERS)


def code(o, places):
    """Python code that gives `o`, with `sympy.core.add.Add` for what is at
    that place, or None."""
    if type(o) in (bool, type(None)):
        return repr(o)
    if isinstance(o, types.ModuleType):
        return None
    if (value := docs_examples.value_of(o)) is not None:
        return ast.unparse(value).replace("Symbol_(", "Symbol(")
    if id(o) in places:
        return places[id(o)]
    if what := docs_examples.described(o):
        path = what.split(" ")[1]
        return path.removeprefix("builtins.")
    if type(o) is dict:
        pairs = [(code(k, places), code(v, places)) for k, v in list(o.items())]
        return "{%s}" % ", ".join(f"{k}: {v}" for k, v in pairs) if all(k and v for k, v in pairs) else None
    what = docs_examples.recorded(o)
    if type(o) not in (tuple, list, set) and isinstance(what, dict) and "expr" in what:
        text = re.sub(r"(Permutation\(\[[\d, ]*\], )(?=\d)", r"\1size=", what["expr"])
        return None if re.search(r"_\(|dummy_index|[a-z]\.[a-zA-Z]", text) else text
    brackets = {tuple: "(%s)", list: "[%s]", set: "{%s}", frozenset: "frozenset({%s})"}.get(type(o))
    if not brackets or o in (set(), frozenset()):
        return None
    items = [code(x, places) for x in o]
    if not all(items):
        return None
    items = sorted(items) if type(o) in (set, frozenset) else items
    return brackets % ("".join(i + ", " for i in items) if len(o) == 1 else ", ".join(items))


def object_text(o, dummies):
    """What `suite/codec.py` writes for an object of a class: the path of one
    that is known, or its text."""
    what = docs_examples.recorded(o)
    if not isinstance(what, dict) or len(what) != 1:
        return None, None
    (kind, text), = what.items()
    if kind == "global":
        return text, None
    text = text[1] if kind == "obj" else text
    if kind not in ("expr", "obj") or len(text) > LONGEST or "\n" in text:
        return None, None
    # (the numbers of Dummy symbols depend on what ran before)
    return None, re.sub(r"(?<=dummy_index=)\d+", lambda m: str(dummies.setdefault(m[0], 900000000 + len(dummies))), text)


def row(module, name, o, places, dummies):
    """The entry, and whether it is one of the constants. `places` has where
    each object was first."""
    here = f"{module}.{name}"
    if isinstance(o, types.ModuleType):
        return f"{name}@{o.__name__}", False
    if o is keyword.iskeyword:  # (a method of a frozenset)
        return name + ("" if module == "keyword" else "=keyword.iskeyword"), False
    owner = getattr(o, "__self__", None)
    if isinstance(owner, random.Random):
        home = "random" if owner is random._inst else "sympy.core.random"
        return name + ("" if home == module else f"={home}.{name}"), False
    if isinstance(o, random.Random):
        return f"{name}?", False
    if type(o) not in (tuple, list, dict, set, frozenset, int, float, str, bool, type(None)):
        if docs_examples.value_of(o) is None:
            if what := docs_examples.described(o):
                kind, path = what.split(" ")
                if kind == "sympy":
                    return f"{name}${'' if path == name else path}", False
                dot = "." if kind == "class" else ""
                return name + dot + ("" if path == here else f"={path}"), False
            if id(o) in places:
                return f"{name}%{places[id(o)]}", False
            path, text = object_text(o, dummies)
            if path:
                places[id(o)] = here
                return name + ("" if path == here else f"={path}"), False
            if text and type(o) is Dimension and o.symbol is not None:
                # (the text has not its symbol)
                places[id(o)] = here
                return f"{name}:sympy.physics.units.dimensions.Dimension({str(o.name)!r}, {str(o.symbol)!r})", True
            if text:
                places[id(o)] = here
                return f"{name}~{text}", True
            if isinstance(o, types.MethodType) and module.startswith("sympy."):
                return name, False  # (`clear_cache` of sympy.core.cache)
            return f"{name}?", False
    if (text := code(o, places)) and len(text) <= LONGEST_CODE:
        return f"{name}:{text}", True
    return f"{name}?", False


def index(text):
    """Rust's table of the modules in `text`: the path, and the bytes from and
    to which its lines go."""
    text = text.encode()
    heads = list(re.finditer(rb"^\[(.*)\]\n", text, re.M))
    ends = [h.start() for h in heads[1:]] + [len(text)]
    rows = [f'    ("{h[1].decode()}", {h.end()}, {end}),' for h, end in zip(heads, ends)]
    assert rows == sorted(rows, key=lambda r: r.split('"')[1])
    at = [h[1] for h in heads].index(b"sympy")
    lines = [x for x in text[heads[at].end():ends[at]].decode().splitlines() if not x.startswith("* ")]
    names = sorted(e[:-1] for x in lines if not re.match(r"\w+[:~]", x) for e in x.split() if re.fullmatch(r"\w+\$", e))
    return "\n".join([
        "// @generated by oracle/gen_tables_modules.py; do not edit",
        "",
        "/// Where the lines of each module are in `generated_modules.txt`, by path.",
        "#[rustfmt::skip]",
        f"pub(super) static MODULES: [(&str, usize, usize); {len(rows)}] = [",
        *rows,
        "];",
        "",
        "/// The names of `sympy` that are `name$` there.",
        "#[rustfmt::skip]",
        f"pub(super) static NAMES_OF_SYMPY: [&str; {len(names)}] = [",
        *(f'    "{n}",' for n in names),
        "];",
        "",
    ])


def main():
    lines = ["# @generated by oracle/gen_tables_modules.py; do not edit"]
    with warnings.catch_warnings(), contextlib.redirect_stdout(io.StringIO()):
        warnings.simplefilter("ignore")
        found = sorted({m.__name__: m for m in modules()}.items())
        places, dummies = {}, {}
        for path, module in found:
            names = sorted(n for n in vars(module) if not n.startswith("__") and n not in ("annotations", "HASH_RANDOMIZATION"))
            rows = [row(path, n, getattr(module, n), places, dummies) for n in names]
            lines.append(f"[{path}]")
            if hasattr(module, "__all__"):
                lines.append("* " + " ".join(module.__all__))
            lines.append(" ".join(r for r, constant in rows if not constant))
            lines += [r for r, constant in rows if constant]
    # (some values are places on the disk: the same ones whoever makes the table)
    here = str(pathlib.Path(sympy.__file__).parent.parent)
    text = "\n".join(lines) + "\n"
    text = text.replace(here, "/home/claude/venv/lib/python3.13/site-packages")
    OUT.write_text(text)
    OUT.with_suffix(".rs").write_text(index(text))


if __name__ == "__main__":
    main()
