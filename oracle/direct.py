"""Runs the source of SymPy's own tests on rsympy.

    python oracle/direct.py [--show] [--update] [sympy.core ...]
    python oracle/direct.py --explain sympy.core.tests.test_add.test_add ...

`./ci.sh suite` replays what SymPy's tests did when they were recorded, call by
call. This gives rsympy the source of a test instead, with the imports and
helpers of its file: rsympy reads it as Python and runs it, and the test's own
`assert`s say whether the answers are right. Left out are the tests that SymPy
skips or expects to fail, and those that need a package that is not
installed.

It fails when an area has fewer tests that pass than `direct_baseline.json`
says (`--update` raises its numbers). `--show` prints the names of all tests
that do not pass; `--explain` runs the statements of a test one by one and
prints the first that does not go through.
"""

import ast
import collections
import contextlib
import importlib
import io
import itertools
import json
import multiprocessing.pool
import pathlib
import sys
import types

import antlr_runtime  # noqa: F401  (before SymPy looks for antlr4)

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent / "suite"))
import codec  # noqa: E402  (before docs_examples loads numpy)
import docs_examples  # noqa: E402
import fuzz  # noqa: E402

del sys.modules["pytest"]  # (docs_examples hides it)

BASELINE = pathlib.Path(__file__).with_name("direct_baseline.json")
LEFT_OUT = {"XFAIL", "SKIP", "slow", "tooslow", "nocache_fail"}
# What of `sympy.testing.pytest` rsympy does not have itself, in its terms.
HELPERS = ast.parse("""
from sympy.core.parameters import _exp_is_pow

def raises_(error, code, *args, **kwargs):
    with raises(error):
        code(*args, **kwargs)
    return True

def _both_exp_pow(func):
    def func_wrap():
        with _exp_is_pow(True):
            func()
        with _exp_is_pow(False):
            func()
    return func_wrap
""").body
NEEDS_PACKAGE = "needs a package"
# What `skip` raises in a helper; no test of SymPy is about this error.
SKIPPED = "MemoryError"


def installed(name):
    try:
        importlib.import_module(name)
    except ImportError:
        return False
    return True


class Rewrite(ast.NodeTransformer):
    """What rsympy has no part of, in other words: it imports only at the top
    of a file. `helper`: not in a test itself."""

    def __init__(self, helper):
        self.imports = []
        self.helper = helper

    def visit(self, node):
        made = super().visit(node)
        if isinstance(made, (ast.FunctionDef, ast.ClassDef)):
            made.imports = self.imports
            made.decorator_list = [d for d in made.decorator_list if mark_name(d) != "skip_under_pyodide"]
        return made

    def visit_Import(self, node):
        self.imports.append(node)
        return ast.Pass()

    def visit_ImportFrom(self, node):
        if node.names[0].name == "*":
            return self.visit_Import(node)
        # (the function may give the name another value later on)
        names = [(a.asname or a.name, a.name) for a in node.names]
        self.imports.append(ast.ImportFrom(
            node.module, [ast.alias(name, f"{as_name}_imported") for as_name, name in names], node.level))
        return [ast.Assign([ast.Name(as_name, ast.Store())], ast.Name(f"{as_name}_imported"), lineno=0)
                for as_name, _ in names]

    def visit_Call(self, node):
        self.generic_visit(node)
        name = getattr(node.func, "id", "")
        if name == "raises" and len(node.args) >= 2:
            node.func.id = "raises_"
        if name == "import_module" and node.args and isinstance(node.args[0], ast.Constant) \
                and not installed(node.args[0].value):
            return ast.Constant(None)
        return node

    def visit_Expr(self, node):
        self.generic_visit(node)
        if getattr(getattr(node.value, "func", None), "id", "") == "skip":
            if self.helper:
                return ast.Raise(ast.Name(SKIPPED))
            return ast.Return(ast.Constant(NEEDS_PACKAGE))
        return node

    def visit_With(self, node):
        # (a warning of a module that is imported)
        only_imports = all(isinstance(n, (ast.Import, ast.ImportFrom)) for n in node.body)
        self.generic_visit(node)
        return ast.If(ast.Constant(True), node.body, []) if only_imports else node


def pytest_import(node):
    """`from pytest import ...` as SymPy's own, without what HELPERS has."""
    if isinstance(node, ast.ImportFrom) and node.module in ("pytest", "sympy.testing.pytest"):
        names = [a for a in node.names if a.name != "_both_exp_pow"]
        return ast.ImportFrom("sympy.testing.pytest", names, 0) if names else ast.Pass()
    return node


def names_in(node):
    return {n.id for n in ast.walk(node) if isinstance(n, ast.Name)}


def made_by(node):
    """The names that a statement at the top of a file gives."""
    if isinstance(node, (ast.FunctionDef, ast.ClassDef)):
        return {node.name}
    if isinstance(node, (ast.Import, ast.ImportFrom)):
        return {(a.asname or a.name).split(".")[0] for a in node.names}
    made = {n.id for n in ast.walk(node) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)}
    # `v.append(...)` makes `v` what it is
    calls = [n.value.func for n in ast.walk(node) if isinstance(n, ast.Expr) and isinstance(n.value, ast.Call)]
    made |= {f.value.id for f in calls if isinstance(f, ast.Attribute) and isinstance(f.value, ast.Name)}
    return made | {n.name for n in ast.walk(node) if isinstance(n, (ast.FunctionDef, ast.ClassDef))}


def mark_name(node):
    node = node.func if isinstance(node, ast.Call) else node
    return node.id if isinstance(node, ast.Name) else ast.unparse(node)


def parameters(function):
    """The keyword arguments of each run that `pytest.mark.parametrize` asks for."""
    runs = []
    for mark in getattr(function, "pytestmark", ()):
        if mark.name == "parametrize":
            names, values = mark.args[:2]
            names = [n.strip() for n in names.split(",")] if isinstance(names, str) else list(names)
            runs.append([dict(zip(names, v if len(names) > 1 else (v,))) for v in values])
    return [{k: v for one in run for k, v in one.items()} for run in itertools.product(*runs)]


class Example:
    def __init__(self, node):
        self.source = ast.unparse(ast.fix_missing_locations(node))


def units_name(value):
    """Where `sympy.physics.units` has this object, if a copy of it would be
    another one: a unit system knows the state of the package, and a dimension
    has a symbol that is not among its args."""
    from sympy.physics import units
    from sympy.physics.units import systems
    from sympy.physics.units.definitions import dimension_definitions
    from sympy.physics.units.systems import cgs

    for module, names in ((systems, ("SI", "MKS", "MKSA", "natural")), (cgs, ("cgs_gauss",)),
                          (dimension_definitions, vars(dimension_definitions).keys() & vars(units).keys())):
        for name in names:
            if getattr(module, name) is value:
                return f"{module.__name__}.{name}"
    return None


def encoded(value):
    """`value` as `ask.rs` reads it, or None."""
    if (name := units_name(value)) is not None:
        return {"global": name}
    try:
        return codec.Codec().encode(value)
    except Exception:  # noqa: BLE001  (whatever it trips over)
        return None


def changes(node, used):
    """Whether this statement at the top of a file is a call that changes one
    of the `used` names (`v.append(..)`, `exec(.., ENV)`) or some setting, or
    a loop with one."""
    if isinstance(node, ast.For):
        return any(changes(n, used) for n in node.body)
    if not (isinstance(node, ast.Expr) and isinstance(node.value, ast.Call)):
        return False
    call = node.value
    owner = [call.func.value] if isinstance(call.func, ast.Attribute) else []
    changed = {a.id for a in owner + call.args if isinstance(a, ast.Name)}
    return changed & used if changed or call.args else True


def needed(test, names, body):
    """The statements at the top of the file that this test and `names` make
    use of."""
    used, before = names_in(test) | names, None
    if "eval" in used:
        # (whatever the text names)
        used |= {n for node in body if isinstance(node, ast.ImportFrom) for n in made_by(node) - {"*"}}
    while used != before:
        before = set(used)
        for node in body:
            if made_by(node) & used or changes(node, used):
                used |= names_in(node)
    for node in body:
        star = isinstance(node, ast.ImportFrom) and node.names[0].name == "*"
        if star or made_by(node) & used or changes(node, used):
            if isinstance(node, (ast.Import, ast.ImportFrom)) and not star:
                names = [a for a in node.names if (a.asname or a.name).split(".")[0] in used]
                node = type(node)(**{**{f: getattr(node, f) for f in node._fields}, "names": names})
            yield node


def with_borrowed(body, name):
    """These statements, with what they import from another test file written
    out before them."""
    for node in body:
        if isinstance(node, ast.ImportFrom) and ".tests." in (node.module or "") and node.module != name:
            names = {a.name for a in node.names}
            other = ast.parse(pathlib.Path(importlib.import_module(node.module).__file__).read_text()).body
            yield from (n for n in with_borrowed(other, node.module)
                        if made_by(n) & names or not getattr(n, "name", "").startswith("test"))
        else:
            yield node


def tests_of(path, name):
    """The name, the steps and the names that rsympy cannot be given, for each
    test of this file."""
    text = path.read_text()
    if "disabled" in text and getattr(importlib.import_module(name), "disabled", False):
        text = "\n".join(f"def {n.name}(): skip('a package')" for n in ast.parse(text).body
                         if isinstance(n, ast.FunctionDef) and n.name.startswith("test"))
    body = [Rewrite(not getattr(n, "name", "").startswith("test")).visit(n) if isinstance(n, (ast.FunctionDef, ast.ClassDef, ast.Assign, ast.If, ast.With)) else pytest_import(n)
            for n in with_borrowed(ast.parse(text).body, name)]
    tests, helpers = [], list(HELPERS)
    for node in body:
        if isinstance(node, ast.FunctionDef) and node.name.startswith("test"):
            tests.append(node)
        else:
            helpers.append(node)
    module = None
    for test in tests:
        marks = {mark_name(d) for d in test.decorator_list}
        if marks & LEFT_OUT:
            continue
        runs = [{}]
        if any(m.startswith("pytest.mark.") for m in marks):
            module = module or importlib.import_module(name)
            runs = parameters(getattr(module, test.name)) or runs
            test.decorator_list = [d for d in test.decorator_list if not mark_name(d).startswith("pytest.")]
        missing = set()
        # (the functions of this file among the arguments, by name)
        functions = {v.__name__ for run in runs for v in run.values()
                     if isinstance(v, types.FunctionType) and v.__module__ == name}
        top = [*needed(test, functions, helpers), test]
        imports = [n for f in top for n in getattr(f, "imports", ())]
        steps = docs_examples.session([Example(n) for n in (*top[:-1], *imports, test)], missing, encoded)
        missing.discard(test.name)
        for i, run in enumerate(runs):
            for k, v in run.items():
                if getattr(v, "__name__", None) in functions:
                    steps.append(["run", f"{k}_{i} = {v.__name__}"])
                elif written := encoded(v):
                    steps.append(["value", f"{k}_{i}", written])
                else:
                    missing.add(k)
            steps.append(["run", f"{test.name}({', '.join(f'{k}={k}_{i}' for k in run)})"])
        yield f"{name}.{test.name}", steps, missing, len(runs)


def outcome(missing, runs, got):
    if missing:
        return "cannot be given", " ".join(sorted(missing))
    if isinstance(got, str):
        return got, ""
    needs = 0
    for i, a in enumerate(got):
        a = a or {}
        if a.get("str") == NEEDS_PACKAGE or a.get("error") == SKIPPED and i >= len(got) - runs:
            needs += 1
            continue
        if "unported" in a:
            return "not ported", a["unported"]
        if "error" in a:
            return "error", a["error"] + ("" if i >= len(got) - runs else " before the test")
        if "panic" in a:
            return "panic", a["panic"]
    # (pytest counts the runs of a test one by one, and skips only these)
    return (NEEDS_PACKAGE if needs == runs else "pass"), ""


def explain(name, root):
    module, _, function = name.rpartition(".")
    for test, steps, missing, runs in tests_of(root.parent.joinpath(*module.split(".")).with_suffix(".py"), module):
        if test != name:
            continue
        print(f"{name}: {' '.join(outcome(missing, runs, fuzz.ask_rsympy([steps])[0]))}")
        single = []
        for step in steps:
            if step[0] == "run" and step[1].partition("(")[0].endswith(f"def {function}"):
                single += [["run", ast.unparse(n)] for n in ast.parse(step[1]).body[0].body]
            elif step[0] != "run" or not step[1].startswith(f"{function}("):
                single.append(step)
        got = fuzz.ask_rsympy([single])[0]
        for code, a in zip([s[1] for s in single if s[0] == "run"], got if isinstance(got, list) else ()):
            if a and ("error" in a or "unported" in a or "panic" in a):
                print(f"  {json.dumps(a)}\n  {code}")
                break


def main(args):
    options = {a for a in args if a.startswith("--")}
    prefixes = [a for a in args if a not in options] or ["sympy"]
    import sympy

    fuzz.Numpy.show_to("")
    root = pathlib.Path(sympy.__file__).parent
    if "--explain" in options:
        for name in prefixes:
            explain(name, root)
        return
    made = []
    for path in sorted(root.rglob("tests/test_*.py")):
        name = ".".join(path.relative_to(root.parent).with_suffix("").parts)
        if any(name.startswith(p) for p in prefixes):
            with contextlib.redirect_stderr(io.StringIO()):
                made += tests_of(path, name)
    parts = [made[i::fuzz.JOBS] for i in range(fuzz.JOBS)]
    with multiprocessing.pool.ThreadPool(fuzz.JOBS) as pool:
        answers = pool.map(lambda p: fuzz.ask_rsympy([steps for _, steps, _, _ in p]), parts)
    count, why = collections.defaultdict(collections.Counter), collections.defaultdict(list)
    for part, got in zip(parts, answers):
        for (name, _, missing, runs), g in zip(part, got):
            what, detail = outcome(missing, runs, g)
            count[name.split(".")[1]][what] += 1
            if what != "pass":
                why[what, detail].append(name.removeprefix("sympy."))
    for (what, detail), names in sorted(why.items(), key=lambda kv: -len(kv[1])):
        print(f"{len(names):6} {what}: {detail[:150]}: {', '.join(names if '--show' in options else names[:3])}")
    total = sum(count.values(), collections.Counter())
    kinds = [k for k, _ in total.most_common()]
    for area, c in [*sorted(count.items()), ("all", total)]:
        print(f"{area:18}", "  ".join(f"{k} {c[k]}" for k in kinds if c[k]))
    baseline = json.loads(BASELINE.read_text()) if BASELINE.exists() else {}
    if prefixes == ["sympy"] and "--update" in options:
        baseline = {a: max(c["pass"], baseline.get(a, 0)) for a, c in sorted(count.items())}
        BASELINE.write_text(json.dumps(baseline, indent=1) + "\n")
    fewer = [a for a, c in count.items() if c["pass"] < baseline.get(a, 0)] if prefixes == ["sympy"] else []
    if fewer:
        sys.exit(f"fewer tests pass than before in {', '.join(fewer)}")


if __name__ == "__main__":
    main(sys.argv[1:])
