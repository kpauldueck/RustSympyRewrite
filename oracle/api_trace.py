"""Finds calls for `api_calls.json` in what SymPy's own tests and docstrings run.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/api_trace.py [MODULE ...]

For the public names that have no call there (`api.py --find` tries arguments;
this watches real ones), this runs SymPy's tests, and writes each call of such a
name down as code: an argument as `suite/codec.py` writes it, or as the call that
made it. The calls that SymPy answers when they are asked alone are kept.
"""

import collections
import contextlib
import importlib
import inspect
import io
import json
import multiprocessing
import os
import pathlib
import signal
import sys
import tempfile
import types

import api
import docs_examples
import sympy
from sympy.combinatorics.free_groups import FreeGroupElement
from sympy.external.pythonmpq import PythonMPQ
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.ddm import DDM
from sympy.polys.matrices.sdm import SDM
from sympy.polys.polyclasses import ANP, DMF, DMP_Python

ID, EVENTS = 4, sys.monitoring.events
WANTED = 6  # calls written down for one name in one file
LONGEST = 900
SECONDS = 150  # for one file
TESTS = pathlib.Path(sympy.__file__).parent


# The parts of an object that its class makes it from: (class, call, parts)
PARTS = {
    DMP_Python: ("sympy.polys.polyclasses.DMP", "({}, {}, {})", lambda o: (o.to_list(), o.dom, o.lev)),
    DMF: ("sympy.polys.polyclasses.DMF", "(({}, {}), {}, {})", lambda o: (o.num, o.den, o.dom, o.lev)),
    ANP: ("sympy.polys.polyclasses.ANP", "({}, {}, {})", lambda o: (o.to_list(), o.mod_to_list(), o.dom)),
    DDM: ("sympy.polys.matrices.ddm.DDM", "({}, {}, {})", lambda o: (list(o), o.shape, o.domain)),
    SDM: ("sympy.polys.matrices.sdm.SDM", "({}, {}, {})", lambda o: (dict(o), o.shape, o.domain)),
    DomainMatrix: ("sympy.polys.matrices.domainmatrix.DomainMatrix", ".from_rep({})", lambda o: (o.rep,)),
    PythonMPQ: ("sympy.external.pythonmpq.PythonMPQ", "({}, {})", lambda o: (o.numerator, o.denominator)),
}


def inner(o):
    """The function under decorators."""
    if isinstance(o, (staticmethod, classmethod)):
        o = o.__func__
    if isinstance(o, property):
        o = o.fget
    o = getattr(o, "func", o) if type(o).__name__ == "cached_property" else o
    with contextlib.suppress(ValueError):
        o = inspect.unwrap(o)
    return o if isinstance(o, types.FunctionType) else None


def targets(public, missing):
    """{code object: (path, kind)} of the functions to watch."""
    out = {}
    for path in missing:
        kind, o = public[path]
        if f := inner(o):
            if kind == "static":
                home, _, last = path.rpartition(".")
                kind = type(vars(public[home][1])[last]).__name__
            out[f.__code__] = (path, kind)
    return out


def head(path, kind):
    module, _, last = path.rpartition(".")
    return f"{kind} {path} as {last}\n{last}"


class Watch:
    def __init__(self, public, missing):
        self.missing = frozenset(missing)
        self.all = public
        self.targets = targets(public, [p for p in missing if public[p][0] != "class"])
        self.found = collections.defaultdict(list)
        self.tried = collections.Counter()
        self.why = collections.defaultdict(collections.Counter)  # what stops a call from being written
        self.made = {}  # id: (object, the code that made it)
        self.busy = False
        self.classes = {c.__code__ for _, o in public.values() if isinstance(o, type)
                        for n in ("__init__", "__new__") if (c := inner(vars(o).get(n)))}
        # what makes objects without a text: found out when they return one
        self.public = targets(public, [p for p, (kind, _) in public.items() if kind != "class"])
        self.makers = set()
        self.pending = {}  # id of a frame: the code of the call
        self.textless = {}  # class: whether the codec has no text for its objects

    def public_class(self, path):
        return self.all[path][1]

    def has_no_text(self, o):
        c = type(o)
        if not str(c.__module__).startswith("sympy.") or isinstance(o, type):
            return False
        if c not in self.textless:
            text = docs_examples.recorded(o)
            self.textless[c] = text is None or "New_(" in str(text)
        return self.textless[c]

    def code_of(self, o):
        """Code for this object, or ValueError."""
        known = self.made.get(id(o))
        if known and known[0] is o:
            return known[1]
        if type(o) in (list, tuple) and o or type(o) is dict:
            items = [x for kv in o.items() for x in kv] if type(o) is dict else o
            if len(items) > 40:
                raise ValueError("long")
            codes = [self.code_of(x) for x in items]
            if type(o) is dict:
                shape = "{{" + ", ".join(["{}: {}"] * len(o)) + "}}"
            else:
                shape = ", ".join(["{}"] * len(o)) + ("," if type(o) is tuple and len(o) == 1 else "")
                shape = f"({shape})" if type(o) is tuple else f"[{shape}]"
            made = api.join(shape, codes)
        elif isinstance(o, types.MethodType):
            made = api.join("({})." + o.__name__, [self.code_of(o.__self__)])
        elif type(o) is types.BuiltinFunctionType and o.__module__ in ("_operator", "math"):
            made = head(f"{o.__module__.strip('_')}.{o.__name__}", "function")
        elif isinstance(o, FreeGroupElement):
            group, powers = self.code_of(o.group), []
            for symbol, n in o.array_form:
                at = o.group.symbols.index(symbol)
                powers.append(f"({{}}).generators[{at}]" + f"**({n})" * (n != 1))
            made = api.join("*".join(powers) or "({}).identity", [group] * max(1, len(powers)))
        elif type(o) in PARTS:
            path, shape, some = PARTS[type(o)]
            made = api.join("{}" + shape, [head(path, "class"), *map(self.code_of, some(o))])
        else:
            if (what := docs_examples.recorded(o)) is None:
                raise ValueError(type(o))
            made = api.code_of(what)
        if made is None or len(made) > LONGEST:
            raise ValueError("long")
        return made

    def arguments(self, frame, skip):
        """The arguments of this call, without the first `skip`."""
        code, values = frame.f_code, frame.f_locals
        n, k = code.co_argcount, code.co_kwonlyargcount
        names = code.co_varnames
        at = n + k
        rest = values[names[at]] if code.co_flags & inspect.CO_VARARGS else ()
        at += bool(code.co_flags & inspect.CO_VARARGS)
        more = values[names[at]] if code.co_flags & inspect.CO_VARKEYWORDS else {}
        shape, codes = [], []
        for v in [*(values[m] for m in names[skip:n]), *rest]:
            shape.append("{}")
            codes.append(self.code_of(v))
        for name, v in [*((m, values[m]) for m in names[n:n + k]), *more.items()]:
            shape.append(name + "={}")
            codes.append(self.code_of(v))
        return ", ".join(shape), codes

    def call(self, start, frame, skip):
        shape, codes = self.arguments(frame, skip)
        code = api.join("{}(" + shape + ")", [start, *codes])
        if code is None or len(code) > LONGEST:
            raise ValueError("long")
        return code

    def start(self, code, _offset):
        target, cls, maker = self.targets.get(code), code in self.classes, code in self.makers
        if not target and not cls and code not in self.public:
            return sys.monitoring.DISABLE
        if not (cls or maker) and (not target or self.enough(target[0])):
            return sys.monitoring.DISABLE
        if self.busy:
            return None
        self.busy = True
        frame = sys._getframe(1)
        try:
            if cls:
                self.creation(frame)
            if maker:
                self.pending[id(frame)] = self.written(*self.public[code], frame)
            if target:
                self.watch(*target, frame)
        except Exception as e:  # (no text for it)
            if target:
                self.why[target[0]][str(e)[:80]] += 1
        finally:
            self.busy = False
        return None

    def returned(self, code, _offset, value):
        if code not in self.public and code not in self.classes:
            return sys.monitoring.DISABLE
        if code not in self.classes and code not in self.makers and not self.busy:
            self.tried[code] += 1
            if self.tried[code] > 30:
                return sys.monitoring.DISABLE
        if self.busy:
            return None
        made = self.pending.pop(id(sys._getframe(1)), None)
        self.busy = True
        try:
            for o, shape in [(value, "{}")] + ([(x, f"({{}})[{i}]") for i, x in enumerate(value[:6])]
                                               if type(value) in (list, tuple) else []):
                if self.has_no_text(o):
                    if made:
                        self.made.setdefault(id(o), (o, api.join(shape, [made])))
                    elif code in self.public:
                        self.makers.add(code)
                        sys.monitoring.restart_events()
        except Exception:
            pass
        finally:
            self.busy = False
        return None

    def creation(self, frame):
        """Remembers what made an object that the codec has no text for."""
        first = frame.f_locals[frame.f_code.co_varnames[0]]
        new = isinstance(first, type)
        cls = first if new else type(first)
        path = f"{cls.__module__}.{cls.__qualname__}"
        above = frame.f_back
        if above.f_code.co_name == frame.f_code.co_name and above.f_code.co_varnames \
                and above.f_locals.get(above.f_code.co_varnames[0]) is first:
            return  # (super().__init__(...))
        if path in self.missing and self.public_class(path) is cls:
            self.watch(path, "class", frame)
        if issubclass(cls, sympy.Basic) or not path.startswith("sympy.") or self.tried[path, "made"] > 400:
            return
        self.tried[path, "made"] += 1
        code = self.call(head(path, "class"), frame, 1)
        if new:
            self.pending[id(frame)] = code
        else:
            self.made[id(first)] = (first, code)

    def written(self, path, kind, frame):
        """The code of this call of a function or method."""
        first = frame.f_locals[frame.f_code.co_varnames[0]] if frame.f_code.co_varnames else None
        home, _, last = path.rpartition(".")
        if kind == "function":
            return self.call(head(path, "function"), frame, 0)
        if kind == "staticmethod":
            return self.call(head(home, "class") + "." + last, frame, 0)
        if kind == "classmethod":
            home = f"{first.__module__}.{first.__qualname__}"
            return self.call(head(home, "class") + "." + last, frame, 1)
        if kind == "property":
            return api.join("({})." + last, [self.code_of(first)])
        if not isinstance(first, self.public_class(home)):
            return self.call(head(home, "class") + "." + last, frame, 0)
        return self.call(api.join("({})." + last, [self.code_of(first)]), frame, 1)

    def enough(self, path):
        return len(self.found[path]) >= WANTED or self.tried[path] > 60

    def watch(self, path, kind, frame):
        some = self.found[path]
        if self.enough(path):
            return
        self.tried[path] += 1
        if kind == "class":
            first = frame.f_locals[frame.f_code.co_varnames[0]]
            here = first if isinstance(first, type) else type(first)
            if f"{here.__module__}.{here.__qualname__}" != path:
                return
            code = self.call(head(path, "class"), frame, 1)
        else:
            code = self.written(path, kind, frame)
        if code and code not in some:
            some.append(code)


def traced(job):
    """{name: calls} that this test file makes."""
    path, missing = job
    watch = Watch(api.public(), missing)
    m = sys.monitoring
    m.use_tool_id(ID, "api_trace")
    m.register_callback(ID, EVENTS.PY_START, watch.start)
    m.register_callback(ID, EVENTS.PY_RETURN, watch.returned)

    def stop(*_):
        raise api.fuzz.TooLong

    signal.signal(signal.SIGALRM, stop)
    sys.modules.pop("pytest", None)  # (docs_examples hides it)
    module = importlib.import_module(path)
    if path.split(".")[-1].startswith("test_"):
        runs = [f for name, f in vars(module).items() if name.startswith("test_") and callable(f)]
    else:
        import doctest
        finder, runner = doctest.DocTestFinder(), doctest.DocTestRunner(verbose=False, optionflags=doctest.ELLIPSIS)
        runs = [lambda t=t: runner.run(t, out=lambda _: None) for t in finder.find(module) if t.examples]
    m.set_events(ID, EVENTS.PY_START | EVENTS.PY_RETURN)
    for f in runs:
        signal.setitimer(signal.ITIMER_REAL, max(3, SECONDS / len(runs)), 1)
        try:
            with contextlib.redirect_stdout(io.StringIO()):
                f()
        except BaseException:  # (a test that is skipped, or fails here)
            pass
        finally:
            signal.setitimer(signal.ITIMER_REAL, 0)
    m.set_events(ID, 0)
    return {k: v for k, v in watch.found.items() if v}, {k: list(v) for k, v in watch.why.items()}


def worker(jobs, results):
    api.limits()
    for job in iter(jobs.get, None):
        try:
            results.put((job[0], traced(job)))
        except BaseException as e:
            results.put((job[0], ({"": [repr(e)]}, {})))
        break  # (each file in a process of its own)


def run(files, missing, count):
    waiting, active, found, reasons = list(files), {}, collections.defaultdict(list), collections.defaultdict(set)
    results = multiprocessing.Queue()
    done = 0
    while waiting or active:
        while waiting and len(active) < count:
            path = waiting.pop()
            jobs = multiprocessing.Queue()
            jobs.put((path, missing))
            p = multiprocessing.Process(target=worker, args=(jobs, results), daemon=True)
            p.start()
            active[path] = p
        try:
            path, (got, why) = results.get(timeout=2 * SECONDS)
        except Exception:
            print("no answer from", *active, file=sys.stderr)
            for p in active.values():
                p.kill()
            active.clear()
            continue
        active.pop(path).join(5)
        done += 1
        if "" in got:
            print(path, *got.pop(""), file=sys.stderr)
        for k, v in why.items():
            reasons[k].update(v)
        new = [k for k in got if k not in found]
        for k, v in got.items():
            found[k] += v
        if done % 50 == 0:
            pathlib.Path("/tmp/api_trace.json").write_text(json.dumps(found, indent=1))
        print(f"{done} {path}: {len(new)} new, {len(found)} in all", file=sys.stderr, flush=True)
    return found, {k: sorted(v) for k, v in reasons.items() if k not in found}


def named(path):
    module, _, last = path.rpartition(".")
    return getattr(sys.modules.get(module), last, None)


def keep(item):
    """The first calls that SymPy answers alone."""
    path, codes = item
    good, weak = [], []
    for code in sorted(dict.fromkeys(codes), key=len)[:12]:
        how = api.usable(code)
        if how == "list":
            code = api.join("{}({})", ["class builtins.list as list\nlist", code])
            how = api.usable(code)
        elif how is None and isinstance(named(path), type) and api.timed(api.value, code) is not None:
            # (the object has no text)
            code = api.join("{}({})", ["class builtins.type as type\ntype", code])
            how = api.usable(code) and "weak"
        elif how is None and isinstance((api.fuzz.ask_sympy(code) or {}).get("str"), str):
            # (its other texts fail)
            code = api.join("{}({})", ["class builtins.str as str\nstr", code])
            how = api.usable(code)
        if how:
            (good if how == "answer" else weak).append(code)
        if len(good) == api.KEPT:
            break
    return path, (good + weak)[:api.KEPT]


def main(args):
    prefixes = tuple(a for a in args if a.startswith("sympy")) or ("sympy",)
    calls = json.loads(api.CALLS.read_text())
    public = api.public()
    # (`--again FILE`: names whose calls make no sense, one per line, get others)
    again = set(pathlib.Path(args[args.index("--again") + 1]).read_text().split()) if "--again" in args else set()
    missing = [p for p, c in calls.items() if (not c or p in again) and p.startswith(prefixes) and p in public]
    files = [name for name, _ in api.modules(prefixes)] if "--docs" in args else []
    for f in sorted(TESTS.rglob("tests/test_*.py")):
        name = "sympy." + ".".join(f.relative_to(TESTS).with_suffix("").parts)
        if name.startswith(prefixes) and not api.python_only(name):
            files.append(name)
    with tempfile.TemporaryDirectory() as scratch:
        os.chdir(scratch)
        found, why = run(files[::-1], missing, 4)
        if "--show" in args:
            pathlib.Path("/tmp/api_trace.json").write_text(json.dumps(found, indent=1))
            pathlib.Path("/tmp/api_trace_why.json").write_text(json.dumps(why, indent=1))
        good = {p: c for p, c in filter(None, api.each(keep, list(found.items()))) if c}
    print(f"{len(missing)} without a call; {len(found)} seen, {len(good)} of them can be asked alone", file=sys.stderr)
    calls = json.loads(api.CALLS.read_text()) | good
    api.CALLS.write_text(json.dumps(dict(sorted(calls.items())), indent=0) + "\n")


if __name__ == "__main__":
    main(sys.argv[1:])
