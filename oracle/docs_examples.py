"""Compares rsympy with SymPy on the examples in SymPy's own docstrings and
in its written documentation (tutorials, guides, ...).

    cargo build --release -p rsympy --example ask
    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/docs_examples.py [MODULE or FILE ...]

Each `>>>` line that is an expression is made one line for `sympify` (names that
the example assigned before are put in place, and the classes and functions it
imported are handed over, as are Python's numbers), and compared as
`oracle/fuzz.py` compares its random problems. Modules are prefixes, such as `sympy.simplify`,
and so are files, such as `doc/src/tutorials`; without any, all of SymPy is taken, and
no area may have more examples that are not answered alike than
`docs_baseline.json` says (`--update` lowers its numbers).

The files of the documentation are not in SymPy's wheel. They are read from its
source distribution, which is downloaded once into `oracle/.sympy_source`.
"""

import ast
import collections
import copy
import doctest
import hashlib
import importlib
import json
import multiprocessing
import os
import pathlib
import pkgutil
import re
import sys
import tarfile
import tempfile
import urllib.request

import fuzz

LONGEST = 1500
# (these set how everything prints from then on, or start a prompt)
PROMPT = ("init_printing", "init_session", "interactive_traversal")
SOURCE = pathlib.Path(__file__).resolve().parent / ".sympy_source" / "sympy-1.14.0.tar.gz"
SOURCE_URL = ("https://files.pythonhosted.org/packages/83/d3/"
              "803453b36afefb7c2bb238361cd4ae6125a569b4db67cd9e79846ba2d68c/sympy-1.14.0.tar.gz")
SOURCE_SHA256 = "d3d3fe8df1e5a0b42f0e7bdf50541697dbe7d23746e894990c030e2b05e72517"
# (these are new functions to `sympify` unless they are handed over)
TYPES = {"bool", "complex", "dict", "float", "frozenset", "int", "list", "range", "set", "str", "tuple"}


class Inline(ast.NodeTransformer):
    """Puts what a name was assigned in its place; `bound` are the names of
    lambdas and comprehensions around."""

    def __init__(self, names):
        self.names, self.used = names, set()

    def visit_Name(self, node):
        if node.id in self.names:
            return copy.deepcopy(self.names[node.id])
        self.used.add(node.id)
        return node

    def visit_Lambda(self, node):
        own = {a.arg for a in node.args.args}
        inner = Inline({k: v for k, v in self.names.items() if k not in own})
        node.body = inner.visit(node.body)
        self.used |= inner.used - own
        return node


def symbols_of(call):
    """`symbols('x y', positive=True)` as the calls of Symbol it makes."""
    if not (isinstance(call, ast.Call) and isinstance(call.func, ast.Name)
            and call.func.id == "symbols" and len(call.args) == 1
            and isinstance(call.args[0], ast.Constant) and isinstance(call.args[0].value, str)
            and ":" not in call.args[0].value and not any(k.arg == "cls" for k in call.keywords)):
        return None
    names = call.args[0].value.replace(",", " ").split()
    return [ast.Call(ast.Name("Symbol"), [ast.Constant(n)], call.keywords) for n in names]


def assign(names, target, value):
    if isinstance(target, ast.Name):
        made = symbols_of(value)
        names[target.id] = made[0] if made and len(made) == 1 else value
    elif isinstance(target, (ast.Tuple, ast.List)) and all(isinstance(t, ast.Name) for t in target.elts):
        items = symbols_of(value) or (value.elts if isinstance(value, (ast.Tuple, ast.List)) else None)
        for i, t in enumerate(target.elts):
            names[t.id] = (items[i] if items and len(items) == len(target.elts)
                           else ast.Subscript(value, ast.Constant(i)))


class Literals(ast.NodeTransformer):
    """Python's own numbers, which `sympify` would read as SymPy's: names for
    them, and what `lines` puts before the code."""

    def __init__(self):
        self.heads = {}

    def visit_Constant(self, node):
        if type(node.value) not in (int, float):
            return node
        kind = type(node.value).__name__
        name = f"{kind}_{re.sub(r'[^0-9a-z]', '_', repr(node.value))}"
        self.heads[name] = f"{kind} {node.value!r} as {name}"
        return ast.Name(name)


def importable(module, name):
    """`class sympy.core.mul.Mul` or `function ...`, or None for another object."""
    try:
        o = getattr(importlib.import_module(module), name)
        module, path = o.__module__, o.__qualname__
        if getattr(importlib.import_module(module), path) is o:
            return f"{'class' if isinstance(o, type) else 'function'} {module}.{path}"
    except (ImportError, AttributeError, TypeError):
        pass
    return None


def lines(examples, known):
    """The lines for sympify that these examples give, each behind the lines
    for what they import (see `fuzz.imported`)."""
    names, unknown, imports = {}, set(), {}

    def shown(value, used):
        head = [f"{imports[n]} as {n}" for n in sorted(used & set(imports))]
        head += [importable("builtins", n) + f" as {n}" for n in sorted(used & TYPES - set(imports))]
        literals = Literals()
        value = literals.visit(value)
        return "\n".join([*head, *literals.heads.values(), ast.unparse(value)])

    for e in examples:
        try:
            body = ast.parse(e.source).body
        except SyntaxError:
            continue
        for node in body:
            if isinstance(node, (ast.Import, ast.ImportFrom)):
                for a in node.names:
                    name = a.asname or a.name
                    names.pop(name, None)
                    imports.pop(name, None)
                    abc = isinstance(node, ast.ImportFrom) and node.module == "sympy.abc"
                    if abc:
                        names[name] = ast.Call(ast.Name("Symbol"), [ast.Constant(a.name)], [])
                    elif name in known:
                        unknown.discard(name)
                    elif (isinstance(node, ast.ImportFrom) and not node.level
                          and (path := importable(node.module, a.name))):
                        imports[name] = path
                        unknown.discard(name)
                    else:
                        unknown.add(name)
                continue
            if isinstance(node, (ast.Assign, ast.Expr)):
                inline = Inline(names)
                value = inline.visit(copy.deepcopy(node.value))
                bad = {n for n in inline.used if n in unknown or n not in known and n not in imports}
                try:
                    code = ast.unparse(value)
                except Exception:
                    code = " " * (LONGEST + 1)
                if bad or len(code) > LONGEST or "\n" in code:
                    for t in getattr(node, "targets", []):
                        for n in ast.walk(t):
                            if isinstance(n, ast.Name):
                                names.pop(n.id, None)
                                imports.pop(n.id, None)
                                unknown.add(n.id)
                    continue
                if isinstance(node, ast.Assign):
                    if len(node.targets) == 1:
                        assign(names, node.targets[0], value)
                        for n in ast.walk(node.targets[0]):
                            if isinstance(n, ast.Name):
                                unknown.discard(n.id)
                    continue
                call = value
                if (isinstance(call, ast.Call) and isinstance(call.func, ast.Name)
                        and call.func.id in ("print", "pprint", "pretty_print") and call.args):
                    call = call.args[0]
                inline = Inline({})
                inline.visit(copy.deepcopy(call))
                yield shown(call, inline.used)
            else:
                for n in ast.walk(node):
                    if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store):
                        unknown.add(n.id)


def documentation(prefixes):
    """The name and the examples of each file of SymPy's documentation."""
    if not SOURCE.exists():
        with urllib.request.urlopen(SOURCE_URL) as answer:
            data = answer.read()
        if hashlib.sha256(data).hexdigest() != SOURCE_SHA256:
            sys.exit(f"{SOURCE_URL} is not the file that was expected")
        SOURCE.parent.mkdir(exist_ok=True)
        SOURCE.write_bytes(data)
    parser = doctest.DocTestParser()
    with tarfile.open(SOURCE) as tar:
        for member in sorted(tar.getmembers(), key=lambda m: m.name):
            name = member.name.partition("/")[2]
            if (not member.isfile() or not name.startswith("doc/src/")
                    or not name.endswith((".rst", ".md"))
                    or not any(name.startswith(p) for p in prefixes)):
                continue
            text = tar.extractfile(member).read().decode()
            try:
                yield name, parser.get_examples(text)
            except ValueError as e:
                print(f"{name}: {e}", file=sys.stderr)


def problems(prefixes):
    import sympy

    known = {}
    exec("from sympy import *", known)
    known = set(known) | TYPES | {"abs", "len", "max", "min", "round", "sorted", "sum"}
    finder = doctest.DocTestFinder(exclude_empty=True)
    seen, out = set(), []

    def add(name, examples):
        for code in lines(examples, known):
            if code not in seen and not any(n in code for n in PROMPT):
                seen.add(code)
                out.append((name, code))

    for info in pkgutil.walk_packages(sympy.__path__, "sympy."):
        name = info.name
        if name.startswith("sympy.interactive"):
            continue  # (these set how everything prints from then on, or start a prompt)
        if ".tests" in name or ".benchmarks" in name or not any(name.startswith(p) for p in prefixes):
            continue
        try:
            module = importlib.import_module(name)
            tests = finder.find(module)
        except (Exception, SystemExit):
            continue
        for test in tests:
            add(test.name, test.examples)
    if any(p.startswith("doc/") for p in prefixes):
        for name, examples in documentation(prefixes):
            add(name, examples)
    return out


def ask(job):
    name, code = job
    return name, code, fuzz.ask_sympy(code)


def area(name):
    """`core` for `sympy.core.mul.prod`, `doc/tutorials` for
    `doc/src/tutorials/intro-tutorial/calculus.rst`."""
    if name.startswith("doc/src/"):
        return "doc/" + name.split("/")[2].removesuffix(".rst").removesuffix(".md")
    return name.split(".")[1]


def main(args):
    update = "--update" in args
    prefixes = [a for a in args if a != "--update"]
    here = os.getcwd()
    baseline = pathlib.Path(__file__).resolve().parent / "docs_baseline.json"
    jobs = problems(prefixes or ["sympy", "doc/src/"])
    with tempfile.TemporaryDirectory() as scratch:  # (some examples write files)
        os.chdir(scratch)
        with multiprocessing.Pool(fuzz.JOBS, maxtasksperchild=200) as pool:
            made = {c: (n, w) for n, c, w in pool.imap(ask, jobs, chunksize=5) if w}
        missing = fuzz.report(made, len(jobs))
        os.chdir(here)
    if prefixes:
        return
    now = collections.Counter({area(n): 0 for n, _ in jobs})
    now.update(area(made[c][0]) for c in missing)
    before = json.loads(baseline.read_text()) if baseline.exists() else {}
    for a, n in sorted(now.items()):
        print(f"{a:20} {n:4} not the same{f' (before: {before[a]})' if a in before else ''}")
    if update:
        best = {a: min(n, before.get(a, n)) for a, n in sorted(now.items())}
        baseline.write_text(json.dumps(best, indent=1) + "\n")
    elif worse := [a for a, n in now.items() if n > before.get(a, 0)]:
        sys.exit(f"more examples than before are not the same in: {', '.join(worse)}")


if __name__ == "__main__":
    if sys.argv[1:] == ["--recheck"]:
        fuzz.recheck()
    else:
        main(sys.argv[1:])
