"""Runs the source of SymPy's own tests on rsympy.

    python oracle/direct.py [--show] [--update] [sympy.core ...]
    python oracle/direct.py --explain sympy.core.tests.test_add.test_add ...
    python oracle/direct.py --packages ...

`./ci.sh suite` replays what SymPy's tests did when they were recorded, call by
call. This gives rsympy the source of a test file instead, statement by
statement: rsympy reads it as Python and runs it, its imports, helpers and
loops too, and the test's own `assert`s say whether the answers are right. SymPy
passes its tests, so nothing runs on its side. Left out are the tests that SymPy
skips or expects to fail, and files whose package is not installed.

It fails when an area has fewer tests that pass than `direct_baseline.json`
says (`--update` raises its numbers). `--show` prints for all tests that do not
pass the first statement that does not go through; `--explain` does so for the
tests that are named.

With `--packages`, rsympy has its numpy, scipy and matplotlib
(`rsympy-numpy`, `rsympy-scipy`, `rsympy-matplotlib`), which are absent otherwise, and only the files that could use
them run; their baseline is `direct_packages_baseline.json`. (`--numpy`: only
numpy, without a baseline.)
"""

import ast
import collections
import contextlib
import importlib
import io
import json
import multiprocessing
import multiprocessing.pool
import os
import pathlib
import sys

PACKAGES = ["numpy"] if "--numpy" in sys.argv else ["numpy", "scipy", "matplotlib"] if "--packages" in sys.argv else []
for package in PACKAGES:  # (before SymPy looks for it; `ci.sh` installs it there)
    sys.path.append(str(pathlib.Path(__file__).with_name(f".{package}")))

import antlr_runtime  # noqa: F401  (before SymPy looks for antlr4)
import fuzz
import sympy

# (seconds for one statement; a busy machine needs them)
os.environ.setdefault("RSYMPY_ASK_LIMIT", "60")

BASELINE = pathlib.Path(__file__).with_name("direct_packages_baseline.json" if PACKAGES else "direct_baseline.json")

ROOT = pathlib.Path(sympy.__file__).parent
# (it looks for the files of SymPy's own tests, to run them with pytest)
NOT_OURS = ("sympy.testing.tests.test_runtests_pytest",)
# (these do not run in SymPy's own run either, or are expected to fail)
LEFT_OUT = ("XFAIL", "SKIP", "skip", "nocache_fail", "tooslow")


def module_of(path):
    return ".".join(path.relative_to(ROOT.parent).with_suffix("").parts)


def helpers(node):
    """The statement, with one import for each name. For an import from another
    test file, what that defines."""
    if isinstance(node, ast.Import):
        return [ast.Import([a]) for a in node.names]
    if isinstance(node, ast.ImportFrom) and node.module and ".tests." in node.module:
        source = ROOT.joinpath(*node.module.split(".")[1:]).with_suffix(".py").read_text()
        body = [n for n in ast.parse(source).body
                if not (isinstance(n, ast.FunctionDef) and n.name.startswith("test"))]
        return [m for n in body for m in helpers(n)]
    if isinstance(node, ast.ImportFrom):
        return [ast.ImportFrom(node.module, [a], 0) for a in node.names]
    return [node]


def marks(test, name):
    return [d for d in test.decorator_list if isinstance(d, ast.Call) and ast.unparse(d.func) == f"pytest.{name}"]


def looped(test):
    """The statements that define a test and run it with each of its cases."""
    listed = marks(test, "mark.parametrize")
    if not listed or len(listed) != len(test.decorator_list):
        return None
    test.decorator_list = []
    return [ast.unparse(test), *cases(listed, lambda names: [call(test.name, names)])]


def call(function, names):
    return f"{function}({', '.join(f'{n}={n}_' for n in names)})"


def cases(listed, lines):
    """The statements `lines(names)` in a loop over the cases that the
    decorators in `listed` give; `n_` has the value of each name `n`."""
    names, loops = [], []
    for d in listed:
        given, values = d.args
        given = ([n.strip() for n in given.value.split(",")] if isinstance(given, ast.Constant)
                 else [n.value for n in given.elts])
        names += given
        loops.append((", ".join(f"{n}_" for n in given), ast.unparse(values)))
    # (pytest skips a case that calls `skip`, not the others)
    case = ["try:", *(f"    {line}" for line in lines(names)), "    skipped_ = False",
            "except Skipped_:", "    pass"]
    code = ["    " * i + f"for {n} in {v}:" for i, (n, v) in enumerate(loops)]
    code += ["    " * len(loops) + line for line in case]
    return ["from sympy.testing.pytest import Skipped as Skipped_", "skipped_ = True",
            "\n".join(code), "if skipped_:\n    raise Skipped_('all cases')"]


def is_test_class(node):
    return isinstance(node, ast.ClassDef) and node.name.startswith("Test")


def arguments(function):
    return [a.arg for a in function.args.args if a.arg != "self"]


def ask(name, fixtures, asked):
    """Adds the fixture `name` to `asked`, behind those that it takes itself."""
    if name in fixtures and name not in asked:
        for f in fixtures[name][1]:
            ask(f, fixtures, asked)
        asked.append(name)


def class_tests(body):
    """`(name, the class and those it derives from, statements)` for each test of
    the classes `TestX`: every case gets an object of its own, with what the
    fixtures give it. Takes pytest's marks away, which only say how to run it."""
    made, fixtures, out = {}, {}, []
    for c in filter(is_test_class, body):
        made[c.name] = {c.name}.union(*(made.get(ast.unparse(b), ()) for b in c.bases))
        methods = [m for m in c.body if isinstance(m, ast.FunctionDef)]
        own = {k: v for b in c.bases for k, v in fixtures.get(ast.unparse(b), {}).items()}
        for m in methods:
            for d in marks(m, "fixture"):
                own[m.name] = (any(k.arg == "autouse" and k.value.value for k in d.keywords), arguments(m))
        fixtures[c.name] = own
        for m in methods:
            listed, skips = marks(m, "mark.parametrize") + marks(c, "mark.parametrize"), marks(m, "mark.skipif")
            others = [d for d in m.decorator_list if d not in [*listed, *skips]]
            m.decorator_list = [d for d in others if not ast.unparse(d).startswith("pytest.")]
            if not m.name.startswith("test") or any(w in ast.unparse(d) for d in others for w in LEFT_OUT):
                continue

            def lines(names):
                asked = []
                for f in [*(f for f, (auto, _) in own.items() if auto), *arguments(m)]:
                    ask(f, own, asked)
                return [f"test_ = {c.name}()",
                        *(f"{f}_ = " + call(f"test_.{f}", own[f][1]) for f in asked),
                        call(f"test_.{m.name}", arguments(m))]
            run = [f"if {ast.unparse(d.args[0])}:\n    raise Skipped_('a mark')" for d in skips]
            run = [*(["from sympy.testing.pytest import Skipped as Skipped_"] if run else []), *run]
            out.append((f"{c.name}.{m.name}", made[c.name], run + (cases(listed, lines) if listed else lines([]))))
        c.decorator_list = []
    return out


def runs(path):
    """Whether SymPy's own run takes the file: some need a package that is
    not here, and say so with `disabled` or fail to import."""
    try:
        with contextlib.redirect_stderr(io.StringIO()):
            module = importlib.import_module(module_of(path))
    except ModuleNotFoundError as e:
        return e.name == "pytest"  # (rsympy has what the tests use of it)
    return not getattr(module, "disabled", False)


def sessions(path):
    """`(name, statements, how many come before the test)` for each test of this file."""
    if PACKAGES and not any(word in path.read_text() for word in ("numpy", "scipy", "lambdify", "matplotlib")):
        return []
    if not runs(path):
        return []
    tree = ast.parse(path.read_text())
    for n in ast.walk(tree):
        if isinstance(n, ast.ImportFrom) and n.level:
            n.module, n.level = ".".join(module_of(path).split(".")[:-n.level] + [n.module]), 0
    body = tree.body
    tests = [n for n in body if isinstance(n, ast.FunctionDef) and n.name.startswith("test")]
    before = [f"__file__ = {str(path)!r}"] + [
        ast.unparse(m) for n in body if n not in tests and not is_test_class(n) for m in helpers(n)]
    out = []
    for t in tests:
        if any(word in ast.unparse(d) for d in t.decorator_list for word in LEFT_OUT):
            continue
        # (a test that ends early or takes arguments stays a function; one that
        # skips itself must not run the rest, which can be very slow)
        whole = t.args.args or any(isinstance(n, (ast.Return, ast.Yield, ast.Global, ast.Nonlocal)) for n in ast.walk(t))
        if not whole and any(isinstance(n, ast.Call) and "skip" in ast.unparse(n.func) for n in ast.walk(t)):
            whole, t.decorator_list = True, []
        run = looped(t) or [ast.unparse(t), f"{t.name}()"] if whole else [ast.unparse(n) for m in t.body for n in helpers(m)]
        if not whole:  # (what comes after `skip(...)` does not run)
            stop = next((i for i, r in enumerate(run) if r.startswith("skip(")), len(run))
            run = run[:stop + 1]
        used = {n.id for n in ast.walk(t) if isinstance(n, ast.Name)} - {t.name}
        # (one test looks for the others in `globals()`)
        given = before + [ast.unparse(o) for o in tests if o.name in used or "globals" in used and o is not t]
        out.append((f"{module_of(path)}.{t.name}", given + run, len(given)))
    for name, classes, run in class_tests(body):
        given = [f"__file__ = {str(path)!r}"]
        for n in body:
            if is_test_class(n):
                given += [ast.unparse(n)] if n.name in classes else []
            elif n not in tests:
                given += [ast.unparse(m) for m in helpers(n)]
        out.append((f"{module_of(path)}.{name}", given + run, len(given)))
    return out


def failure(answer):
    if isinstance(answer, dict):
        for word in ("unported", "error", "panic"):
            if word in answer:
                return f"{word}: {answer[word]}"
    return None


def outcome(code, before, answers):
    """How the test ends: what it is, the reason, and the statement."""
    if isinstance(answers, str):
        return answers, "", ""
    for i, a in enumerate(answers):
        # (what fails before the test counts for the tests that use it)
        if i >= before and isinstance(a, dict):
            for word in ("unported", "error", "panic"):
                if word in a:
                    return ("skipped" if a[word] == "Skipped" else word), a[word], code[i]
    return "pass", "", ""


def main(args):
    options = {a for a in args if a.startswith("--")}
    names = [a for a in args if a not in options] or ["sympy"]
    asked = tuple(names)
    files = [p for p in sorted(ROOT.rglob("tests/test_*.py"))
             if (module_of(p).startswith(asked) or any(n.startswith(module_of(p) + ".") for n in names))
             and module_of(p) not in NOT_OURS]
    with multiprocessing.Pool(fuzz.JOBS) as pool:
        made = [s for part in pool.map(sessions, files, chunksize=1) for s in part if s[0].startswith(asked)]
    first = [["orders", "any"]] + [["packages", p] for p in PACKAGES]
    parts = [made[i::fuzz.JOBS] for i in range(fuzz.JOBS)]
    with multiprocessing.pool.ThreadPool(fuzz.JOBS) as pool:
        answers = pool.map(lambda p: fuzz.ask_rsympy([[*first, *(["run", c] for c in s)] for _, s, _ in p]), parts)
    count, why = collections.defaultdict(collections.Counter), collections.defaultdict(list)
    for part, got in zip(parts, answers):
        for (name, code, before), g in zip(part, got):
            what, detail, statement = outcome(code, before, g)
            count[name.split(".")[1]][what] += 1
            if what not in ("pass", "skipped"):
                why[what, detail[:150]].append((name, statement))
    for (what, detail), tests in sorted(why.items(), key=lambda kv: (-len(kv[1]), kv[0])):
        print(f"{len(tests):6} {what}: {detail}: {', '.join(n.removeprefix('sympy.') for n, _ in tests[:3])}")
        if options & {"--show", "--explain"}:
            for name, statement in tests:
                print(f"  [{name}]\n    " + statement[:300].replace("\n", "\n    "))
    total = sum(count.values(), collections.Counter())
    kinds = [k for k, _ in total.most_common()]
    for area, c in [*sorted(count.items()), ("all", total)]:
        print(f"{area:18}", "  ".join(f"{k} {c[k]}" for k in kinds if c[k]))
    if names != ["sympy"] or "--numpy" in options:
        return
    baseline = json.loads(BASELINE.read_text())
    if "--update" in options:
        baseline = {a: max(c["pass"], baseline.get(a, 0)) for a, c in sorted(count.items())}
        BASELINE.write_text(json.dumps(baseline, indent=1) + "\n")
    if fewer := [f"{a} ({c['pass']}, not {baseline[a]})" for a, c in count.items() if c["pass"] < baseline.get(a, 0)]:
        sys.exit(f"fewer tests pass than before in {', '.join(fewer)}")


if __name__ == "__main__":
    main(sys.argv[1:])
