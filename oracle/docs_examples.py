"""Compares rsympy with SymPy on the examples in SymPy's own docstrings and
in its written documentation (tutorials, guides, ...).

    cargo build --release -p rsympy --example ask
    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/docs_examples.py [MODULE or FILE ...]

The `>>>` lines of a docstring or a page run one after the other on both sides,
as at Python's prompt: `examples/ask.rs` has a session for it. What an expression
gives and what a statement prints is compared as `oracle/fuzz.py` compares its
random problems. Modules of SymPy are not objects in rsympy, so `sm.sin` after
`import sympy as sm` is handed over as a class or function with a name of its
own, and lines that need numpy or another package are left out.

Modules are prefixes, such as `sympy.simplify`, and so are files, such as
`doc/src/tutorials`; without any, all of SymPy is taken, and no area may have more
statements that are not answered alike than `docs_baseline.json` says (`--update`
lowers its numbers).

The files of the documentation are not in SymPy's wheel. They are read from its
source distribution, which is downloaded once into `oracle/.sympy_source`.
"""

import ast
import collections
import contextlib
import doctest
import hashlib
import importlib
import io
import json
import multiprocessing
import multiprocessing.pool
import os
import pathlib
import pkgutil
import re
import subprocess
import sys
import tarfile
import tempfile
import types
import urllib.request

import antlr_runtime  # noqa: F401  (before SymPy looks for antlr4)
import fuzz

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent / "suite"))
import codec  # noqa: E402

fuzz.Numpy.load()
# (`sympy.testing.pytest` does other things where it is installed)
sys.modules["pytest"] = None

# (these set how everything prints from then on, or start a prompt)
PROMPT = ("init_printing", "init_session", "interactive_traversal")
SOURCE = pathlib.Path(__file__).resolve().parent / ".sympy_source" / "sympy-1.14.0.tar.gz"
SOURCE_URL = ("https://files.pythonhosted.org/packages/83/d3/"
              "803453b36afefb7c2bb238361cd4ae6125a569b4db67cd9e79846ba2d68c/sympy-1.14.0.tar.gz")
SOURCE_SHA256 = "d3d3fe8df1e5a0b42f0e7bdf50541697dbe7d23746e894990c030e2b05e72517"


def loaded(name):
    """The module, as if numpy was not there: that is only for SymPy itself."""
    if name.split(".")[0] == "numpy":
        raise ImportError(name)
    return importlib.import_module(name)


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


# modules of Python's own whose functions rsympy may know
MODULES = {"math", "cmath", "itertools", "functools", "operator", "string", "textwrap", "warnings"}


def described(o):
    """How `ask.rs` names this object in an import, or None."""
    import sympy

    if isinstance(o, types.ModuleType):
        return None
    for name in (getattr(o, "__name__", None), getattr(o, "name", None), "S", "Q", "pi", "E", "I", "oo", "nan", "zoo", "true", "false", "EmptySet", "Reals"):
        if isinstance(name, str) and name in sympy.__all__ and getattr(sympy, name) is o:
            return f"sympy {name}"
    from sympy.assumptions.assume import global_assumptions
    if o is global_assumptions:
        return "function sympy.assumptions.assume.global_assumptions"
    module, name = getattr(o, "__module__", None), getattr(o, "__qualname__", None)
    if not (module and name and "." not in name):
        return None
    if module.startswith("mpmath.") and hasattr(o, "__self__"):  # (a method of `mpmath.mp`)
        return f"function mpmath.{name}"
    if getattr(sys.modules.get(module), name, o) is not o and module.startswith("sympy."):
        # (a deprecated name: a function around the other one, with its name)
        for m, there in sorted(sys.modules.items()):
            if m.startswith("sympy.") and vars(there).get(name) is o:
                return f"function {m}.{name}"
    return importable(module, name)


def recorded(o):
    """How `suite/codec.py` writes this object, or None."""
    if isinstance(o, types.ModuleType):
        return None
    try:
        return codec.Codec().encode(o)
    except codec.Unencodable:
        return None


class Modules(ast.NodeTransformer):
    """Gives `sm.sin` a name of its own, and collects the imports for it."""

    def __init__(self, modules):
        self.modules, self.imports, self.unknown = modules, {}, False

    def visit_Attribute(self, node):
        path, at = [], node
        while isinstance(at, ast.Attribute):
            path.append(at.attr)
            at = at.value
        if not (isinstance(at, ast.Name) and at.id in self.modules):
            return self.generic_visit(node)
        o, name = self.modules[at.id], at.id
        while path and isinstance(o, types.ModuleType):
            name += "_" + path[-1]
            origin = o.__name__, path.pop()
            o = getattr(o, origin[1], None)
        made = value_of(o)
        if made is None:
            if what := described(o):
                self.imports[name] = ["import", f"{what} as {name}"]
            elif o is not None and (what := recorded(o)):
                self.imports[name] = ["value", name, what, origin]
            else:
                self.unknown = True
                return node
            made = ast.Name(name)
        for a in reversed(path):
            made = ast.Attribute(made, a)
        return made

    def visit_Name(self, node):
        self.unknown |= node.id in self.modules
        return node


class Inner(ast.NodeTransformer):
    """Takes the imports out of functions and blocks: `found` has them."""

    def __init__(self):
        self.found = []

    def visit_ImportFrom(self, node):
        try:
            module = importlib.import_module(node.module)
        except ImportError:
            module = None
        names = [a for a in node.names if a.name != "*"]
        if module and len(names) == len(node.names) and not all(hasattr(module, a.name) for a in names):
            for a in names:
                with contextlib.suppress(ImportError):
                    importlib.import_module(f"{node.module}.{a.name}")
            if not all(hasattr(module, a.name) for a in names):
                return ast.Raise(ast.Name("ImportError"))
        self.found.append(node)
        return ast.Pass()

    def visit_Import(self, node):
        self.found.append(node)
        return ast.Pass()


def value_of(o):
    """The code for a number or a symbol of `sympy.abc`."""
    import sympy

    if type(o) in (int, float, str):
        return ast.Constant(o)
    if type(o) is sympy.Symbol and o == sympy.Symbol(o.name):
        return ast.Call(ast.Name("Symbol_"), [ast.Constant(o.name)], [])
    return None


def session(examples, left_out=None):
    """The steps of these examples for `ask.rs`. What needs a module that
    rsympy has no part of is left out; `left_out` collects its names."""
    # (unknown: the names of what rsympy has not, and where that is)
    steps, modules, unknown = [], {}, {}

    def bind(name, o, *origin):
        unknown.pop(name, None)
        modules.pop(name, None)
        if isinstance(o, types.ModuleType):
            if o.__name__.split(".")[0] in MODULES | {"sympy"}:
                modules[name] = o
            else:
                unknown[name] = origin or (o.__name__, None)
        elif (value := value_of(o)) is not None:
            add_symbol(value)
            steps.append(["run", f"{name} = {ast.unparse(value)}"])
        elif what := described(o):
            steps.append(["import", f"{what} as {name}"])
        elif origin and (what := recorded(o)):
            steps.append(["value", name, what, origin])
        else:
            unknown[name] = origin

    def add_symbol(tree):
        if any(isinstance(n, ast.Name) and n.id == "Symbol_" for n in ast.walk(tree)):
            line = ["import", "class sympy.core.symbol.Symbol as Symbol_"]
            if line not in steps:
                steps.append(line)

    for e in examples:
        try:
            body = ast.parse(e.source).body
        except SyntaxError:
            continue
        todo = body[:]
        while todo:
            node = todo.pop(0)
            if isinstance(node, ast.Import):
                for a in node.names:
                    try:
                        o = loaded(a.name)
                    except ImportError:
                        o = sys  # (a module that is not known here)
                    bind(a.asname or a.name.split(".")[0],
                         o if a.asname else sys.modules[o.__name__.split(".")[0]])
                continue
            if isinstance(node, ast.ImportFrom):
                try:
                    module = loaded(node.module)
                except (ImportError, TypeError, AttributeError):
                    module = None
                for a in node.names:
                    if a.name == "*" and node.module == "sympy":
                        steps.append(["import", "*"])
                    elif a.name == "*":
                        names = getattr(module, "__all__", [n for n in vars(module or sys) if n[0] != "_"])
                        for n in names if module else ():
                            bind(n, getattr(module, n), module.__name__, n)
                    else:
                        if module and not hasattr(module, a.name):
                            try:
                                importlib.import_module(f"{node.module}.{a.name}")
                            except ImportError:
                                pass
                        bind(a.asname or a.name, getattr(module, a.name, sys), node.module, a.name)
                continue
            inner = Inner()
            node = inner.visit(node)
            if inner.found:
                todo[:0] = [*inner.found, node]
                continue
            code = ast.unparse(node)
            stored = {n.id for n in ast.walk(node) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)}
            stored |= {node.name} if isinstance(node, (ast.FunctionDef, ast.ClassDef)) else set()
            inside = stored
            if isinstance(node, (ast.Assign, ast.AugAssign)):  # (`a = a.f()` uses an older `a`)
                inside = {n.id for n in ast.walk(node.value) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)}
            used = {n.id for n in ast.walk(node) if isinstance(n, ast.Name)
                    and (isinstance(n.ctx, ast.Load) or isinstance(node, ast.AugAssign))} - inside
            inline = Modules(modules)
            node = inline.visit(node)
            if isinstance(node, (ast.FunctionDef, ast.ClassDef)):
                # (it may not get to what is unknown)
                for n in sorted(used & set(unknown)):
                    if unknown[n]:
                        steps.append(["missing", n, unknown.pop(n)])
            if used & set(unknown) or inline.unknown or any(n in code for n in PROMPT):
                if left_out is not None:
                    left_out.update(used & set(unknown) or {"a module"})
                unknown.update(dict.fromkeys(stored))
                continue
            for n in stored:
                unknown.pop(n, None)
                modules.pop(n, None)
            steps += inline.imports.values()
            add_symbol(node)
            steps.append(["run", ast.unparse(ast.fix_missing_locations(node))])
    return steps


def changes_from_run_to_run(name, code):
    """Whether a statement prints a measured time: `clock` of the page on
    `fu`, which is the page's own function."""
    return name.endswith("/simplify/fu.rst") and code.startswith("clock(")


def ask_session(job):
    name, steps = job
    with contextlib.redirect_stderr(io.StringIO()):
        return name, steps, fuzz.ask_sympy(steps)


def compare_step(want, got):
    """As `fuzz.compare`, for one statement."""
    def clean(x):
        return re.sub(r"0x[0-9a-f]+", "0x", x) if isinstance(x, str) else x

    if isinstance(got, str):
        return got, want, got
    want, got = [{k: clean(v) for k, v in (a or {}).items()} for a in (want, got)]
    if "unported" in got:
        return "unported", got["unported"], None
    if not any(isinstance(v, dict) and "unported" in v for v in got.values()):
        if want.get("printed") != got.get("printed"):
            return "answer" if "error" in want or "error" in got else "printed", want, got
        if set(want) != set(got):
            return "answer", want, got
        if "repr" not in want:
            return None if want == got else ("answer", want, got)
    if "error" in want or "error" in got:
        return fuzz.compare(want, got)
    return fuzz.compare({k: want.get(k) for k in fuzz.TEXTS}, {k: got.get(k) for k in fuzz.TEXTS})


def without_compiler(runs, want):
    """The numbers of the statements whose answer needs a compiled module.
    SymPy raises `CodeWrapError` where no C or Fortran compiler (or no Cython)
    is installed, and what uses its result then has no name to use. rsympy
    computes such a function itself, so there is no answer of SymPy's to
    compare it with."""
    left_out, unmade = set(), set()
    for i, (code, w) in enumerate(zip(runs, want)):
        names = [n for n in ast.walk(ast.parse(code)) if isinstance(n, ast.Name)]
        made = {n.id for n in names if isinstance(n.ctx, ast.Store)}
        error = (w or {}).get("error")
        if error == "CodeWrapError" or error == "NameError" and unmade & {n.id for n in names}:
            left_out.add(i)
            unmade |= made
        else:
            unmade -= made
    return left_out


def report_sessions(made, show=True):
    """Prints what differs; `made` has (name, steps, SymPy's answers).
    Returns how many statements were compared, and for each area the
    number that is not the same."""
    parts = [made[i::fuzz.JOBS] for i in range(fuzz.JOBS)]
    with multiprocessing.pool.ThreadPool(fuzz.JOBS) as pool:
        answers = pool.map(lambda p: fuzz.ask_rsympy([s for _, s, _ in p]), parts)
    found, count, bad = [], 0, collections.Counter()
    for part, got in zip(parts, answers):
        for (name, steps, want), g in zip(part, got):
            runs = [c for k, c, *_ in steps if k == "run"]
            left_out = without_compiler(runs, want)
            left_out |= {i for i, code in enumerate(runs) if changes_from_run_to_run(name, code)}
            count += len(want) - len(left_out)
            g = [g] * len(want) if isinstance(g, str) else g
            differs = {i: d for i, w in enumerate(want) if i not in left_out and (d := compare_step(w, g[i]))}
            if differs:
                found.append((name, steps, want, runs, differs))
    for hashes in "123" if found else "":
        r = subprocess.run([sys.executable, "-W", "ignore", str(pathlib.Path(__file__).resolve()), "--recheck"],
                           env=dict(os.environ, PYTHONHASHSEED=hashes), text=True, check=True,
                           input=json.dumps([f[1] for f in found]), stdout=subprocess.PIPE,
                           stderr=subprocess.DEVNULL)
        for (_, _, want, _, differs), again in zip(found, json.loads(r.stdout)):
            for i in list(differs):
                if again and i < len(again) and compare_step(want[i], again[i]):
                    del differs[i]
    unported, example = collections.Counter(), {}
    for name, _, _, runs, differs in sorted(found, key=lambda f: f[0]):
        bad[name] += len(differs)
        for i, (what, w, g) in differs.items():
            if what == "unported":
                unported[w] += 1
                example.setdefault(w, f"[{name}] {runs[i]}")
            elif show:
                print(f"## [{name}] {what}: {runs[i]}\n  sympy {w}\n  rust  {g}")
    for why, n in unported.most_common() if show else ():
        print(f"{n:6} not ported: {why[:150]}: {example[why][:250]}")
    return count, bad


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


def docstrings(prefixes):
    """The name and the examples of each docstring of SymPy."""
    import sympy

    finder = doctest.DocTestFinder(exclude_empty=True)
    seen = set()
    for info in pkgutil.walk_packages(sympy.__path__, "sympy."):
        name = info.name
        if (name.startswith("sympy.interactive")  # (see PROMPT)
                or ".tests" in name or ".benchmarks" in name
                or not any(name.startswith(p) for p in prefixes)):
            continue
        try:
            tests = finder.find(importlib.import_module(name))
        except (Exception, SystemExit):
            continue
        for test in tests:
            if test.name not in seen:
                seen.add(test.name)
                yield test.name, test.examples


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
    pages = [p for p in prefixes or ["doc/src/"] if p.startswith("doc/")]
    modules = [p for p in prefixes or ["sympy"] if not p.startswith("doc/")]
    found = [*(documentation(pages) if pages else ()), *(docstrings(modules) if modules else ())]
    jobs = [(n, steps) for n, examples in found if (steps := session(examples))]
    with tempfile.TemporaryDirectory() as scratch:  # (some examples write files)
        os.chdir(scratch)
        made = [m for m in fuzz.alone(ask_session, jobs) if m[2]]
        count, bad = report_sessions(made)
        os.chdir(here)
    print(f"{count} statements compared, {sum(bad.values())} not the same")
    if prefixes:
        for name, n in bad.most_common(40):
            print(f"{n:6} {name}")
        return
    now = collections.Counter({area(n): 0 for n, _ in jobs})
    for name, n in bad.items():
        now[area(name)] += n
    before = json.loads(baseline.read_text()) if baseline.exists() else {}
    for a, n in sorted(now.items()):
        print(f"{a:20} {n:4} not the same{f' (before: {before[a]})' if a in before else ''}")
    if update:
        best = {a: min(n, before.get(a, n)) for a, n in sorted(now.items())}
        baseline.write_text(json.dumps(best, indent=1) + "\n")
    if worse := [a for a, n in now.items() if n > before.get(a, 0)]:
        sys.exit(f"more examples than before are not the same in: {', '.join(worse)}")


if __name__ == "__main__":
    if sys.argv[1:] == ["--recheck"]:
        fuzz.recheck()
    else:
        main(sys.argv[1:])
