"""Differential vectors for sympy.multipledispatch.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_multipledispatch.py

Writes oracle/diff/core_multipledispatch.json, replayed by
crates/rsympy-core/tests/diff_multipledispatch.rs. SymPy's own tests of this
package use classes and functions of the test file. Here both sides build
those from the same data, a vector's `params`:

- `classes`: `[name, [bases], hash]`. Each has the hash that is given
  (through its metaclass), so everything that SymPy decides by `hash(cls)`,
  which is an address and differs in each process, is decided the same way
  on each run and in Rust: which signature of an ambiguous pair is first, the
  order of the set of pairs, the text of the warning.
  The builtins have no such hash; no vector depends on theirs.
- `run`: steps of a script (see `Script`), whose outcomes are the answer.
"""

import functools
import gc
import inspect
import pathlib
import random
import sys
import warnings

import sympy.physics.quantum.transforms  # noqa: F401  (has a Dispatcher)
from sympy.multipledispatch import conflict, core, dispatcher, utils
from sympy.multipledispatch.dispatcher import (Dispatcher, MDNotImplementedError,
                                               MethodDispatcher)

sys.path.append(str(pathlib.Path(__file__).parent / "suite"))

import gen_tables_multipledispatch as tables  # noqa: E402
from exprenc import vector, write  # noqa: E402

BUILTINS = {"object": object, "type": type, "int": int, "float": float, "str": str,
            "bool": bool, "list": list, "tuple": tuple, "NoneType": type(None)}


# ---------------------------------------------------------------------------
# classes from data

class Meta(type):
    def __hash__(cls):
        return cls.__dict__["number"]


def build(rows):
    found = dict(BUILTINS)
    for name, bases, number in rows:
        found[name] = Meta(name, tuple(found[b] for b in bases), {"number": number})
    return found


def names(sig):
    return [c.__name__ for c in sig]


# ---------------------------------------------------------------------------
# single functions

def with_classes(fn):
    """fn(classes, *args), with `classes` made from the vector's params."""
    def make(rows):
        return lambda *args: fn(build(rows), *args)
    return make


def sigs_of(found, sigs):
    return [tuple(found[c] for c in s) for s in sigs]


def two(fn):
    return with_classes(lambda found, a, b: fn(*sigs_of(found, [a, b])))


def pairs(found, sigs):
    return [[names(a), names(b)] for a, b in conflict.ambiguities(sigs_of(found, sigs))]


def order(found, sigs):
    return [names(s) for s in conflict.ordering(sigs_of(found, sigs))]


def real_type(t):
    return next(p for p, c in KNOWN.items() if c is t)


def lookup(sigs, types):
    """Which signature a dispatcher with these takes."""
    d = Dispatcher("f")
    for s in sigs:
        d.add(tuple(KNOWN[c] for c in s), "-".join(s), on_ambiguity=lambda *_: None)
    return [d.dispatch(*(KNOWN[c] for c in t)) for t in types]


OPS = {
    "mro": with_classes(lambda found, c: [k.__name__ for k in type.mro(found[c])]),
    "supercedes": two(conflict.supercedes),
    "consistent": two(conflict.consistent),
    "ambiguous": two(conflict.ambiguous),
    "edge": two(conflict.edge),
    "edge_by_name": two(lambda a, b: conflict.edge(a, b, names)),
    "ambiguities": with_classes(pairs),
    "super_signature": with_classes(
        lambda found, sigs: names(conflict.super_signature(sigs_of(found, sigs)))),
    "ordering": with_classes(order),
}

UTILS = {
    "expand_tuples": utils.expand_tuples,
    "toposort": lambda pairs: utils._toposort(dict(pairs)),
    "reverse_dict": lambda pairs: utils.reverse_dict(dict(pairs)),
    "groupby_mod3": lambda v: utils.groupby(lambda n: n % 3, v),
}


# ---------------------------------------------------------------------------
# scripts

KINDS = {"pos": inspect.Parameter.POSITIONAL_ONLY,
         "any": inspect.Parameter.POSITIONAL_OR_KEYWORD,
         "var": inspect.Parameter.VAR_POSITIONAL,
         "kw": inspect.Parameter.KEYWORD_ONLY}


class Hashed:
    """The hash of a dispatcher is its number in the script, for the set of
    those that wait for restart_ordering."""
    __slots__ = ()

    def __hash__(self):
        return NUMBERS[id(self)]


# (a subclass has its own `__doc__`, None unless it is given)
class Plain(Hashed, Dispatcher):
    __slots__ = ()
    __doc__ = Dispatcher.__dict__["__doc__"]


class Method(Hashed, MethodDispatcher):
    __doc__ = MethodDispatcher.__doc__


NUMBERS = {}


class Script:
    """Runs the steps; each gives its outcome and the warnings."""

    def __init__(self, params):
        self.classes = build(params.get("classes", ()))
        self.functions = {f["id"]: self.function(f) for f in params["functions"]}
        self.dispatchers = {}
        self.namespaces = {}
        self.calls = []
        self.keep = []

    def type(self, t):
        """A class by its name; a list is a union; a number is itself."""
        if isinstance(t, list):
            return tuple(map(self.type, t))
        return self.classes[t] if isinstance(t, str) else t

    def types(self, sig):
        return tuple(map(self.type, sig))

    def value(self, v):
        """An argument: `{"is": "A"}` is an object of the class A."""
        return self.classes[v["is"]]() if isinstance(v, dict) else v

    def function(self, spec):
        def run(*args, **kwargs):
            what = spec["does"]
            if what == "even" and args[-1] % 2 or what == "pass":
                raise MDNotImplementedError
            if what == "error":
                raise NotImplementedError("mine")
            if what == "value":
                raise ValueError("mine")
            return [spec["id"], *(type(a).__name__ for a in args), *kwargs]
        run.__name__ = spec.get("name", spec["id"])
        run.__doc__ = spec.get("doc")
        run.__signature__ = inspect.Signature([
            inspect.Parameter(name, KINDS[kind], annotation=inspect.Parameter.empty
                              if of is None else self.type(of))
            for name, kind, of in spec.get("params", [["x", "any", None]])])
        return run

    def handler(self, name):
        if name == "log":
            return lambda d, amb: self.calls.append(
                [d.name, [[names(a), names(b)] for a, b in amb]])
        if name == "count":  # (what is no accident for classes of any hash)
            return lambda d, amb: self.calls.append([d.name, len(amb)])
        if name == "raise":
            def raises(d, amb):
                raise ValueError("ambiguous")
            return raises
        return {"warn": dispatcher.ambiguity_warn,
                "ignore": dispatcher.ambiguity_register_error_ignore_dup}[name]

    def name_of(self, f):
        if f is None:
            return None
        return next((k for k, g in self.functions.items() if g is f), type(f).__name__)

    def step(self, op, *args):
        d = self.dispatchers.get(args[0]) if args and isinstance(args[0], str) else None
        if op in ("new", "new_method"):
            cls = Plain if op == "new" else Method
            d = cls(args[0], *args[1:])
            NUMBERS[id(d)] = len(self.keep) * 7919 + 5
            self.keep.append(d)
            self.dispatchers[args[0]] = d
        elif op == "add":
            _, sig, f, *more = args
            return d.add(self.types(sig), self.functions[f], *map(self.handler, more))
        elif op == "register":
            _, sig, f, *more = args
            kw = {"on_ambiguity": self.handler(m) for m in more}
            f = self.functions[f]
            return d.register(*self.types(sig), **kw)(f) is f
        elif op == "reorder":
            return d.reorder(*map(self.handler, args[1:]))
        elif op == "call":
            return d(*map(self.value, args[1]), **dict.fromkeys(args[2:], 1))
        elif op == "call_bound":  # instance.f(*args), and Class.f for None
            owner = self.classes[args[1]]
            d = d.__get__(args[2] and self.value(args[2]), owner)
            return d(*map(self.value, args[3]))
        elif op == "bind":
            return d.__get__(self.value(args[1]), None) is d
        elif op == "dispatch":
            return self.name_of(d.dispatch(*self.types(args[1])))
        elif op == "dispatch_iter":
            return [self.name_of(f) for f in d.dispatch_iter(*self.types(args[1]))]
        elif op == "resolve":
            return self.name_of(d.resolve(self.types(args[1])))
        elif op == "ordering":
            return [names(s) for s in d.ordering]
        elif op == "funcs":
            return [[names(s), self.name_of(f)] for s, f in d.funcs.items()]
        elif op == "doc":
            return d.__doc__
        elif op == "help":
            return d._help(*map(self.value, args[1]))
        elif op == "source":
            return d._source(*map(self.value, args[1]))
        elif op == "str":
            return [str(d), repr(d)]
        elif op == "copy":  # what pickling does
            new = type(d).__new__(type(d))
            new.__setstate__(d.__getstate__())
            NUMBERS[id(new)] = len(self.keep) * 7919 + 5
            self.keep.append(new)
            self.dispatchers[args[1]] = new
        elif op == "halt":
            dispatcher.halt_ordering()
        elif op == "restart":
            dispatcher.restart_ordering(*map(self.handler, args))
        elif op == "decorate":
            # @dispatch(*sig, namespace=ns)  def f
            sig, f, ns, *more = args
            kw = {} if ns is None else {"namespace": self.namespaces.setdefault(ns, {})}
            if more:
                kw["on_ambiguity"] = self.handler(more[0])
            d = core.dispatch(*self.types(sig), **kw)(self.functions[f])
            self.dispatchers[f"{ns}.{d.name}"] = d
            return type(d).__name__
        elif op == "class_body":
            # class C: @dispatch(*sig) def f(self, x), one after the other
            body = {}
            for sig, f in args[1]:
                # (the class body is the frame that calls the decorator)
                f = self.functions[f]
                scope = {"decorator": core.dispatch(*self.types(sig)), "function": f}
                exec("answer = decorator(function)", scope, body)
                body[f.__name__] = body.pop("answer")
            for k, d in body.items():
                self.dispatchers[f"{args[0]}.{k}"] = d
            return [[k, len(d.funcs), type(d).__name__] for k, d in body.items()]
        else:
            raise SystemExit(f"unknown step {op}")
        return None

    def run(self, steps):
        out = []
        for step in steps:
            self.calls = []
            with warnings.catch_warnings(record=True) as caught:
                warnings.simplefilter("always")
                try:
                    v = self.step(*step)
                except Exception as exc:  # noqa: BLE001: the answer
                    # (the text of an AttributeError has the name of our subclass)
                    text = "" if isinstance(exc, AttributeError) else str(exc)
                    v = [type(exc).__name__, text]
            seen = [[w.category.__name__, str(w.message)] for w in caught]
            out.append([v, *seen, *self.calls])
        return out


def run_script(params):
    core.global_namespace.clear()
    dispatcher._unresolved_dispatchers.clear()
    dispatcher._resolve[0] = True
    kept = dispatcher._unresolved_dispatchers
    try:
        # (a set that has grown iterates in another order)
        dispatcher._unresolved_dispatchers = set()
        script = Script(params)
        return script.run(params["run"])
    finally:
        dispatcher._unresolved_dispatchers = kept
        dispatcher._resolve[0] = True


# ---------------------------------------------------------------------------
# the cases

rng = random.Random(1)


def number():
    """Like the hash of a class: an address, shifted."""
    return rng.choice([rng.randrange(2**43), rng.randrange(2**43),
                       rng.randrange(-2**62, 2**62), rng.randrange(20)])


def hierarchy(n):
    """n classes, each below some of those before it."""
    rows = []
    while len(rows) < n:
        above = [r[0] for r in rows]
        k = min(rng.choice([0, 1, 1, 1, 2, 2, 3]), len(above))
        new = [chr(65 + len(rows)), rng.sample(above, k), number()]
        if new[2] in [r[2] for r in rows]:
            continue
        try:
            build([*rows, new])
        except TypeError:  # (no MRO)
            continue
        rows.append(new)
    return rows


def signature(rows, n, extra=()):
    return [rng.choice([r[0] for r in rows] + list(extra)) for _ in range(n)]


def distinct(sigs):
    return [list(s) for s in dict.fromkeys(map(tuple, sigs))]


TEST_CLASSES = [["A", [], 1000], ["B", ["A"], 2000], ["C", [], 3000]]
CORE_CLASSES = [["A", [], 71], ["B", [], 52], ["C", ["A"], 33], ["D", ["C"], 94],
                ["E", ["C"], 15]]


def conflicts():
    def vec(op, rows, *args):
        return vector(op, list(args), OPS[op](rows), classes=rows)

    # test_conflict.py
    A, B, C = "ABC"
    for a, b in [([B], [A]), ([B, A], [A, A]), ([B, A], [A, B]), ([A], [B]), ([A], [A]),
                 ([B], [B]), ([A], [C]), ([A, B], [A, B]), ([B, A], [B]), ([B, A], [B, C]),
                 ([A, B], [B, B]), ([A, B], [B, A]), ([], [])]:
        for op in ("supercedes", "consistent", "ambiguous", "edge"):
            yield vec(op, TEST_CLASSES, a, b)
    for sigs in ([[A]], [[A], [B]], [[A, B], [B, A]], [[A, A, B], [A, B, A], [B, A, A]],
                 [["object"], ["type"]], [], [[A], [A, B]], [[]]):
        yield vec("super_signature", TEST_CLASSES, sigs)
    for sigs in ([[A], [B], [A, B], [B, A], [A, C]],
                 [[A], [B], [A, B], [B, A], [A, C], [B, B]],
                 [[A, A], [A, B], [B, A], [B, B], [A, C]], [], [[]], [[], [A], [A, B]]):
        yield vec("ambiguities", TEST_CLASSES, sigs)
        yield vec("ordering", TEST_CLASSES, sigs)
    # signatures given twice
    for sigs in ([[A], [A]], [[A], [B], [B]], [[A], [A], [B]], [[A, B], [B, A], [A, B]]):
        yield vec("ambiguities", TEST_CLASSES, sigs)
        yield vec("ordering", TEST_CLASSES, sigs)
    # classes that cannot be
    yield vec("mro", [["A", [], 1], ["B", ["A"], 2], ["C", ["A", "B"], 3]], "C")
    yield vec("mro", [["A", [], 1], ["B", [], 2], ["C", ["A", "B"], 3],
                      ["D", ["B", "A"], 4], ["E", ["C", "D"], 5]], "E")
    yield vec("mro", [["A", [], 1], ["B", ["A", "A"], 2]], "B")
    yield vec("mro", [["A", ["object"], 1], ["B", ["int"], 2], ["C", ["A", "B"], 3]], "C")

    for _ in range(20):
        rows = hierarchy(rng.randrange(3, 9))
        yield vec("mro", rows, rows[-1][0])
        for n in (1, 2, 2, 3):
            # (`object` and the builtins have a hash, too, that is not known)
            a, b = signature(rows, n, ["object", "int"]), signature(rows, n, ["object"])
            for op in ("supercedes", "consistent", "ambiguous", "edge_by_name"):
                yield vec(op, rows, a, b)
            sigs = [signature(rows, n) for _ in range(rng.randrange(2, 9))]
            yield vec("super_signature", rows, sigs)
            sigs += [signature(rows, rng.randrange(3)) for _ in range(rng.randrange(3))]
            yield vec("ambiguities", rows, distinct(sigs))
            yield vec("ordering", rows, distinct(sigs))
        yield vec("ordering", rows, distinct(signature(rows, 2, ["object", "int"])
                                             for _ in range(12)))
        yield vec("ambiguities", rows, distinct(signature(rows, 2) for _ in range(25)))
        yield vec("ordering", rows, [signature(rows, 1) for _ in range(6)])


def utilities():
    def vec(op, arg):
        return vector(op, [arg], UTILS[op])

    for v in ([], [1, 2], [1, (2, 3)], [(1, 2), (3, 4), 5], [(1, 2), (3, 4), (5, 6)],
              [()], [1, ()], [((1, 2), 3), 4], [(1,)], [((),)]):
        yield vec("expand_tuples", v)
    graphs = [
        [], [(1, (2, 3)), (2, (3,))], [(1, (2,)), (2, (1,))], [(1, (1,))], [(1, (2, 2))],
        [(1, ()), (2, ()), (3, ())], [(3, (1,)), (2, (1,)), (1, ())],
        [(1, (2,)), (2, (3,)), (3, (2,))], [("a", (1, 2)), ("b", (2, 3)), ("c", ())],
        [(1, (9, 8)), (2, (8, 9))], [(1, (5,)), (5, (6,)), (2, (6, 5))],
    ]
    for _ in range(40):
        n = rng.randrange(2, 9)
        nodes = rng.sample(range(n), n)
        acyclic = rng.random() < 0.8
        graphs.append([(a, tuple(rng.sample(later, rng.randrange(min(4, len(later) + 1)))))
                       for i, a in enumerate(nodes)
                       for later in [nodes[i + 1:] if acyclic else nodes]])
        rng.shuffle(graphs[-1])
    for g in graphs:
        yield vec("toposort", g)
        yield vec("reverse_dict", g)
    for v in ([], [1, 2, 3, 4, 5, 6, 7, 8], [5, 5, -1, 0]):
        yield vec("groupby_mod3", v)


def f(id, does="", **more):
    return {"id": id, "does": does, **more}


def params(*types, first=()):
    return [[n, "any", None] for n in first] + [
        [f"x{i}", "any", t] for i, t in enumerate(types)]


DOC = "Doc of the multimethod itself"
DOCS = [f("one", doc=" Docstring number one "), f("two", doc="\n    Number two\n\n    more\n"),
        f("three"), f("four", doc="")]
A, B, C, D, E = ({"is": k} for k in "ABCDE")


def scripts():
    def script(functions, *run, classes=CORE_CLASSES):
        given = {"classes": classes, "functions": functions, "run": list(run)}
        return vector("script", [], functools.partial(run_script, given), **given)

    inc, dec = f("inc"), f("dec")
    # test_dispatcher.py
    yield script(
        [inc, dec], ["new", "f"], ["str", "f"], ["add", "f", ["int"], "inc"],
        ["add", "f", ["float"], "dec"], ["resolve", "f", ["int"]],
        ["dispatch", "f", ["int"]], ["dispatch", "f", ["bool"]], ["dispatch", "f", ["str"]],
        ["call", "f", [1]], ["call", "f", [1.0]], ["call", "f", [True]],
        ["call", "f", ["hello"]], ["call", "f", [1, 2]], ["call", "f", []],
        ["call", "f", [1], "key"], ["funcs", "f"], ["ordering", "f"])
    yield script([inc], ["new", "f"], ["register", "f", [["int", "float"]], "inc"],
                 ["call", "f", [1]], ["call", "f", [1.0]], ["funcs", "f"])
    yield script(
        [inc, dec], ["new", "f"],
        ["add", "f", [["int", "float"], ["str", "list", "tuple"]], "inc"], ["funcs", "f"],
        ["add", "f", [[["int", "bool"], "str"], "NoneType"], "dec"], ["funcs", "f"],
        ["add", "f", [[]], "dec"], ["add", "f", [[], "int"], "dec"], ["funcs", "f"],
        ["add", "f", [["int", 3]], "dec"], ["funcs", "f"], ["ordering", "f"],
        ["call", "f", [True, None]], ["call", "f", [2.5, [1]]])
    yield script([inc, dec], ["new_method", "f"], ["register", "f", ["list"], "inc"],
                 ["register", "f", ["object"], "dec"], ["call", "f", [3]],
                 ["call_bound", "f", "A", A, [3]], ["call_bound", "f", "A", A, [[3]]],
                 ["call_bound", "f", "A", None, [[3]]], ["bind", "f", B],
                 ["call", "f", [3]], ["call", "f", []], ["str", "f"], ["doc", "f"],
                 ["help", "f", [3]], ["copy", "f", "g"], ["call", "g", [3]],
                 ["ordering", "g"], ["doc", "g"])
    for handler in ("log", "warn", "ignore", "raise"):
        yield script(
            [inc], ["new", "f"], ["add", "f", ["A", "A"], "inc", handler],
            ["add", "f", ["C", "A"], "inc", handler], ["call", "f", [C, C]],
            ["add", "f", ["A", "C"], "inc", handler], ["ordering", "f"], ["funcs", "f"],
            ["call", "f", [C, C]], ["call", "f", [D, C]], ["call", "f", [B, C]],
            ["add", "f", ["C", "C"], "inc", handler], ["call", "f", [C, C]])
    yield script([inc], ["new", "f"], ["add", "f", [1], "inc"],
                 ["add", "f", ["int", 1, "A"], "inc"], ["funcs", "f"], ["source", "f", [1]])
    yield script(
        DOCS, ["new", "f", DOC], ["doc", "f"], ["add", "f", ["object", "object"], "one"],
        ["add", "f", ["int", "int"], "two"], ["add", "f", ["float", "float"], "three"],
        ["add", "f", ["str", "float"], "four"], ["doc", "f"], ["help", "f", [1, 1]],
        ["help", "f", [1.0, 2.0]], ["help", "f", ["", 2.0]], ["help", "f", [1]],
        ["copy", "f", "g"], ["doc", "g"], ["funcs", "g"], ["ordering", "g"],
        ["call", "g", [1, 2]], ["str", "g"], ["source", "g", []])
    yield script(DOCS, ["new", "f", ""], ["add", "f", ["A", "B"], "one", "ignore"],
                 ["add", "f", ["A", "C"], "two", "ignore"],
                 ["add", "f", ["C", "A"], "two", "ignore"], ["doc", "f"],
                 ["help", "f", [C, C]])
    yield script(
        [inc, dec], ["new", "f"], ["halt"], ["add", "f", ["int", "object"], "inc", "count"],
        ["add", "f", ["object", "int"], "dec", "count"], ["ordering", "f"],
        ["dispatch", "f", ["int", "int"]], ["dispatch", "f", ["object", "int"]],
        ["call", "f", [1, 2]], ["restart", "count"], ["call", "f", [1, 2.5]],
        ["restart", "count"], classes=[])
    yield script(
        [inc, dec], *(["new", n] for n in "fghijkl"), ["halt"],
        *(["add", n, s, "inc"] for n in "gjflhki" for s in (["A", "C"], ["C", "A"])),
        ["add", "f", ["A", "A"], "dec"], ["restart", "log"], ["ordering", "f"],
        ["halt"], *(["add", n, ["A", "D"], "inc"] for n in "ljk"), ["restart"],
        ["ordering", "k"], ["add", "k", ["D", "A"], "dec"])
    # found by its types, the function is not in an ordering that is out of date
    yield script([f("no", "pass"), inc], ["new", "f"], ["halt"], ["add", "f", ["A"], "no"],
                 ["call", "f", [A]], ["call", "f", [C]], ["restart"], ["call", "f", [A]])
    yield script([f("no", "pass"), inc], ["new", "f"], ["add", "f", ["object"], "inc"],
                 ["halt"], ["add", "f", ["A"], "no"], ["call", "f", [A]], ["call", "f", [C]],
                 ["restart"], ["call", "f", [A]], ["call", "f", [C]])
    yield script(
        [inc, f("even", "even"), f("no", "pass"), f("error", "error"), f("value", "value")],
        ["new", "f"], ["add", "f", ["object"], "inc"], ["add", "f", ["int"], "even"],
        ["call", "f", ["hello"]], ["call", "f", [2]], ["call", "f", [3]],
        ["call", "f", [1, 2]], ["add", "f", ["bool"], "even"], ["call", "f", [True]],
        ["call", "f", [False]], ["dispatch_iter", "f", ["bool"]],
        ["add", "f", ["float"], "no"], ["call", "f", [1.0]], ["add", "f", ["object"], "no"],
        ["call", "f", [1.0]], ["call", "f", [3]], ["add", "f", ["object"], "error"],
        ["call", "f", [3]], ["add", "f", ["object"], "value"], ["call", "f", [3]],
        ["call", "f", [None]])
    yield script(
        [inc], ["new", "f"], *(["add", "f", s, "inc", "ignore"] for s in (
            ["A", "B"], ["B", "A"], ["A", "C"], ["C", "A"])),
        ["call", "f", [B, C]], ["call", "f", [C, B]], ["call", "f", [B, B]], ["funcs", "f"],
        ["ordering", "f"], ["dispatch", "f", ["B", "C"]],
        classes=[["A", [], 9], ["B", ["A"], 3], ["C", ["A"], 6]])
    # the handler raises: the cache keeps its functions
    yield script([inc, dec], ["new", "f"], ["add", "f", ["A", "object"], "inc"],
                 ["call", "f", [A, C]], ["add", "f", ["object", "C"], "dec", "raise"],
                 ["add", "f", ["A", "C"], "dec", "raise"], ["call", "f", [A, C]],
                 ["dispatch", "f", ["A", "C"]])
    # signatures from annotations
    yield script(
        [f("a", params=params("int", "A")), f("b", params=params("int", None)),
         f("c", params=[]), f("d", params=params(["int", "float"])),
         f("e", params=params("C", first=["self"])), f("g", params=params(7)),
         f("h", params=[["x", "pos", "str"], ["y", "any", "B"], ["z", "kw", None]]),
         f("i", params=[["z", "var", "str"], ["y", "kw", "B"]])],
        *(s for kind, n in (("new", "p"), ("new_method", "m"))
          for s in ([kind, n], *(["register", n, [], k] for k in "abcdeghi"),
                    ["funcs", n], ["ordering", n])),
        ["call", "p", []], ["call", "p", [1, A]], ["call", "p", ["", B]])

    # test_core.py
    x1, x2 = [["x", "any", None]], [["x", "any", None], ["y", "any", None]]
    s1 = [["self", "any", None], *x1]
    yield script(
        [f("f1", name="f", params=x1), f("f2", name="f", params=x1), f("g", params=x1)],
        ["decorate", ["int"], "f1", "n"], ["decorate", ["int"], "g", "n"],
        ["decorate", ["float"], "f2", "n"], ["call", "n.f", [1]], ["call", "n.g", [1]],
        ["call", "n.f", [1.0]], ["call", "n.f", ["hello"]], ["funcs", "n.f"],
        ["decorate", ["str"], "f1", None], ["decorate", ["list"], "g", None],
        ["decorate", ["str"], "f2", "other"], ["funcs", "None.f"], ["funcs", "other.f"],
        ["decorate", [1], "g", "third"], ["decorate", ["int"], "g", "third"],
        ["decorate", [1], "g", None], ["funcs", "None.g"])
    for sigs, calls in [
        ([["A"], ["B"]], [[A], [B], [C], [D], [1]]),
        ([["A", "A"], ["A", "B"]], [[A, A], [A, C], [A, B], [C, B], [B, B]]),
        ([["A"], ["C"]], [[D], [E], [A]]), ([["A", "B"], ["C", "B"]], [[D, B], [A, B]]),
        ([["A", "C"], ["C", "A"]], [[A, C], [C, A], [C, C], [D, E]]),
    ]:
        yield script([f("f1", name="f", params=x2), f("f2", name="f", params=x2)],
                     ["decorate", sigs[0], "f1", "n"], *(["call", "n.f", c] for c in calls),
                     ["decorate", sigs[1], "f2", "n"], *(["call", "n.f", c] for c in calls))
    yield script([f("f1", name="f")], ["decorate", [["A", "C"]], "f1", "n"],
                 ["call", "n.f", [A]], ["call", "n.f", [C]])
    yield script(
        [f("f1", name="f", params=s1), f("f2", name="f", params=s1),
         f("g", params=s1), f("h", params=x2), f("h2", name="h", params=x2)],
        ["class_body", "Foo", [[["float"], "f1"], [["int"], "f2"], [["int"], "g"]]],
        ["call_bound", "Foo.f", "A", A, [1]], ["call_bound", "Foo.f", "A", A, [1.0]],
        ["call_bound", "Foo.g", "A", A, [1]], ["call_bound", "Foo.g", "A", None, [1]],
        ["call_bound", "Foo.g", "A", A, [""]],
        # without `self`, it is a plain dispatcher in the global namespace
        ["class_body", "Bar", [[["A", "A"], "h"], [["A", "C"], "h2"]]],
        ["call", "Bar.h", [A, A]], ["call", "Bar.h", [C, C]], ["class_body", "Baz", []],
        ["class_body", "Baz", [[["A", "D"], "h"], [["int"], "f1"]]], ["funcs", "Baz.h"],
        ["funcs", "Baz.f"])

    # anything
    for _ in range(40):
        rows = hierarchy(rng.randrange(3, 8))
        n = rng.choice([1, 2, 2, 2, 3])
        does = [f(k, rng.choice(["", "", "", "pass"])) for k in "pqrstu"]
        run = [["new", "f"]]
        halted = False
        for _ in range(rng.randrange(4, 12)):
            sig = signature(rows, n)
            if rng.random() < 0.2:
                sig[0] = signature(rows, 2)
            run.append(["add", "f", sig, rng.choice("pqrstu"),
                        rng.choice(["warn", "ignore", "ignore", "log"])])
            if rng.random() < 0.15:
                halted = not halted
                run.append(["halt"] if halted else ["restart", rng.choice(["warn", "ignore"])])
            run.append(["call", "f", [{"is": c} for c in signature(rows, n)]])
        run += [["ordering", "f"], ["funcs", "f"], ["restart"], ["ordering", "f"], ["doc", "f"]]
        run += [["dispatch_iter", "f", signature(rows, n)] for _ in range(3)]
        yield script(does, *run, classes=rows)


# ---------------------------------------------------------------------------
# the dispatchers of SymPy itself

KNOWN = tables.classes()
REAL = {d.name: [[real_type(c) for c in s] for s in d.funcs]
        for d in gc.get_objects() if type(d) is Dispatcher and d.funcs}


def real():
    """The order SymPy's own functions are tried in, and which is taken."""
    for name, sigs in sorted(REAL.items()):
        yield vector("real_ordering", [sigs], lambda sigs: [
            [real_type(c) for c in s]
            for s in conflict.ordering([tuple(KNOWN[c] for c in s) for s in sigs])],
            name=name)
        yield vector("real_ambiguities", [sigs], lambda sigs: sorted(
            sorted([real_type(c) for c in s] for s in pair) for pair in
            conflict.ambiguities([tuple(KNOWN[c] for c in s) for s in sigs])), name=name)
        used = sorted({c for s in sigs for c in s})
        below = [p for p, c in KNOWN.items()
                 if p.startswith("sympy.") and any(issubclass(c, KNOWN[u]) for u in used)]
        types = [[rng.choice(below) for _ in rng.choice(sigs)] for _ in range(12)]
        yield vector("real_dispatch", [sigs, types], lookup, name=name)
    subclasses = [["builtins.tuple", "collections.abc.Iterable"],
                  ["sympy.core.containers.Tuple", "collections.abc.Iterable"],
                  ["sympy.core.symbol.Symbol", "collections.abc.Iterable"],
                  ["builtins.bool", "builtins.int"], ["builtins.int", "builtins.bool"]]
    for a, b in subclasses:
        yield vector("real_issubclass", [a, b], lambda a, b: issubclass(KNOWN[a], KNOWN[b]))


# ---------------------------------------------------------------------------
# objects as the recordings of SymPy's tests hold them

def events():
    # (they can hold a class as the function that is registered, but no
    # function)
    import codec
    from sympy import Integer, Mul, Symbol, Tuple, cos, sin

    def dispatchers():
        d = Dispatcher("f")
        yield d
        d = Dispatcher("g", doc="text")
        d.add((int,), sin)
        d.add((float,), cos)
        d.add((object,), Tuple)
        d(0.0)
        yield d
        d = MethodDispatcher("m")
        d.add((Symbol, object), Mul)
        d.add((object, Symbol), Tuple, on_ambiguity=lambda *_: None)
        yield d

    calls = [
        ("add", (int, str), sin), ("add", ((int, bool), Symbol), cos), ("add", (5,), sin),
        ("add", (Symbol, Integer), sin, dispatcher.ambiguity_register_error_ignore_dup),
        ("dispatch", int), ("dispatch", bool), ("dispatch", str, int),
        ("dispatch", Symbol, Symbol), ("dispatch",), ("resolve", (float,)), ("source", 1.5, 2),
        ("__call__", 0), ("__call__", 1, 2), ("reorder",),
    ]
    for i in range(3):
        for name, *args in calls:
            d = list(dispatchers())[i]
            if name == "source" and i == 1:
                continue
            texts = [codec.Codec().encode(d)["obj"][1], name, codec.json.dumps(
                [codec.Codec().encode(a) for a in args])]

            def run(*_, d=d, name=name, args=args):
                with warnings.catch_warnings():
                    warnings.simplefilter("ignore")
                    try:
                        answer = getattr(d, name)(*args)
                    except Exception as exc:  # noqa: BLE001: the answer
                        answer = type(exc).__name__
                    else:
                        answer = codec.json.dumps(codec.Codec().encode(answer))
                    return [answer, codec.Codec().encode(d)["obj"][1]]
            yield vector("event", texts, run)


if __name__ == "__main__":
    write("multipledispatch",
          [*conflicts(), *utilities(), *scripts(), *real(), *events()],
          "sympy.multipledispatch: the order and choice of signatures, dispatchers, "
          "namespaces")
