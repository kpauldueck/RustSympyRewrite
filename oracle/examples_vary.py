"""Compares rsympy with SymPy on SymPy's own examples, changed a little.

    cargo build --release -p rsympy --example ask
    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/examples_vary.py SEED N [MODULE ...]

The seeds are every docstring statement (as `docs_variations.py` reads them)
and every recorded call of `api_calls.json`. Each variation changes one to
three things: another small number, a fraction, a negative number or 0;
another symbol, or one with assumptions; x for x**2 or x + 1; an option
turned over; two arguments exchanged; the call made on the result of the
example before it. Modules take turns, so each gets about N / modules.

--mode=sensible keeps every argument sensible: a number keeps its sign and
stays a whole number (0 and 1 stay), and the same number becomes the same
number everywhere in the statement; a symbol only gets a name the statement
does not use, the same everywhere; options turn over; no result of one
example is given to another. What differs there is a real gap.
--mode=types gives one or two arguments another type with the same value:
a list as a tuple, range, generator or dict view, a tuple as a list, an int
as Integer, Fraction or bool, a str as a Symbol and back, a set as a
frozenset, an expression as its text.
--mode=negative makes one number negative and nothing else: it finds where
a negative count or size is taken for a huge one, or panics.

Prints a table per module: compared, different, not ported. A variation whose
own example already differs is counted apart ("example differs"). An error of
the same type is alike (as in `fuzz.compare`).
"""

import ast
import re
import collections
import json
import multiprocessing
import multiprocessing.pool
import os
import pathlib
import random
import subprocess
import sys
import tempfile
import time

import docs_examples
import docs_variations
import fuzz

HERE = pathlib.Path(__file__).resolve().parent
SMALL = [-3, -2, -1, 0, 1, 2, 3, 4, 5, 7, 10]
FACTS = ["positive", "real", "integer", "negative", "nonzero", "nonnegative", "odd", "even", "prime"]
LETTERS = ["x", "y", "z", "t", "a", "b", "n", "k"]
FLIPPABLE = {True: False, False: True}


def seeds():
    """(module, name, code) of every docstring statement and recorded call."""
    out = [(n.split(".")[1], n, c) for n, c in docs_variations.problems(["sympy"])]
    calls = json.loads((HERE / "api_calls.json").read_text())
    for name, codes in calls.items():
        for c in codes if isinstance(codes, list) else [codes]:
            if isinstance(c, str):
                out.append((name.split(".")[1] if "." in name else name, name, c))
    return out


class Vary(ast.NodeTransformer):
    """Makes one to three changes, each at a place chosen at random."""

    def __init__(self, r, heads, mode="wild"):
        self.r, self.heads, self.mode = r, heads, mode
        self.symbols = {}
        self.ints = {}  # (sensible) the same number becomes the same number
        self.names = {}  # (sensible) a name becomes one other name everywhere
        self.taken = set()
        self.rate = r.choice([.1, .2, .35])
        self.changes = 0

    def chance(self, p=1):
        return self.changes < 3 and self.r.random() < p * self.rate

    def changed(self, node):
        self.changes += 1
        return node

    def head(self, kind, value):
        name = f"{kind}_{str(value).replace('-', '_')}"
        self.heads[name] = f"{kind} {value} as {name}"
        return ast.Name(name)

    def imported(self, name):
        self.heads[name] = docs_examples.importable("sympy", name) + f" as {name}"
        return ast.Name(name)

    def visit_Name(self, node):
        h = self.heads.get(node.id, "")
        if h.startswith("int ") and self.mode == "negative":
            old = int(h.split()[1])
            if self.changes or old < 0 or self.r.random() > .5:
                return node
            return self.changed(self.head("int", -old if old else self.r.choice([-1, -2])))
        if h.startswith("int ") and self.mode == "sensible" and int(h.split()[1]) in self.ints:
            return self.head("int", self.ints[int(h.split()[1])])
        if h.startswith("int ") and self.mode == "sensible" and not self.chance(1.5):
            self.ints.setdefault(int(h.split()[1]), int(h.split()[1]))
            return node
        if h.startswith("int ") and self.mode == "sensible":
            # the same kind of number: a positive one stays positive, 0 and
            # 1 stay (they are often an index or a flag), no fractions
            old = int(h.split()[1])
            if old in (0, 1):
                return node
            if old in self.ints:
                return self.head("int", self.ints[old])
            sign = 1 if old > 0 else -1
            top = min(max(abs(old) + 3, 2 * abs(old)), 10**6) if abs(old) < 10**6 else abs(old) + 10
            new = abs(old)
            while new == abs(old):
                new = self.r.randint(2, top) if abs(old) < 10**6 else abs(old) + self.r.randint(1, 10)
            new *= sign
            self.ints[old] = new
            return self.changed(self.head("int", new))
        if self.mode != "wild":
            return node
        if h.startswith("int ") and self.chance(1.5):
            old = int(h.split()[1])
            how = self.r.random()
            if how < .55:
                return self.changed(self.head("int", self.r.choice([n for n in SMALL if n != old] + [old + 1, 2 * old])))
            if how < .75:
                return self.changed(self.head("int", -old if old else -1))
            if how < .85:
                return self.changed(self.head("int", 0))
            # a fraction: Rational(old, q)
            q = self.head("int", self.r.choice([2, 3, 4, 5]))
            return self.changed(ast.Call(self.imported("Rational"), [node, q], []))
        return node

    def visit_Constant(self, node):
        if self.mode == "negative":
            return node
        if node.value in FLIPPABLE and isinstance(node.value, bool) and self.chance(2):
            return self.changed(ast.Constant(FLIPPABLE[node.value]))
        return node

    def visit_keyword(self, node):
        self.generic_visit(node)
        return node

    def visit_Call(self, node):
        self.generic_visit(node)
        f = node.func
        if isinstance(f, ast.Name) and f.id == "Symbol" and node.args and isinstance(node.args[0], ast.Constant):
            # (the same symbol becomes the same thing everywhere)
            if self.mode == "sensible":
                # only renamed, one name to one new name that the code does not use
                old = node.args[0].value
                if old not in self.names:
                    self.names[old] = old
                    free = [s for s in LETTERS if s not in self.taken]
                    if free and self.chance(1.5):
                        self.names[old] = self.r.choice(free)
                        self.taken.add(self.names[old])
                        self.changes += 1
                return ast.Call(f, [ast.Constant(self.names[old])], node.keywords)
            key = ast.dump(node)
            if key not in self.symbols:
                new, how = node, self.r.random()
                if self.mode == "sensible":
                    # another name, or the same with an assumption, the same everywhere
                    how = how * .55
                if self.mode != "negative" and self.chance(1.5):
                    if how < .35 and not node.keywords:
                        new = ast.Call(f, node.args, [ast.keyword(self.r.choice(FACTS), ast.Constant(True))])
                    elif how < .55:
                        other = self.r.choice([s for s in LETTERS if s != node.args[0].value])
                        new = ast.Call(f, [ast.Constant(other)], node.keywords)
                    elif how < .8:
                        new = ast.BinOp(node, ast.Pow(), self.head("int", 2))
                    else:
                        new = ast.BinOp(node, ast.Add(), self.head("int", 1))
                    self.changes += 1
                self.symbols[key] = new
            return self.symbols[key]
        positional = [a for a in node.args if not isinstance(a, ast.Starred)]
        if self.mode == "wild" and len(positional) == len(node.args) >= 2 and self.chance(.4):
            i, j = self.r.sample(range(len(node.args)), 2)
            node.args[i], node.args[j] = node.args[j], node.args[i]
            return self.changed(node)
        return node


# functions whose string arguments are names, not expressions
NAMING = {"Symbol", "symbols", "Dummy", "Wild", "Function", "var", "Str", "Idx", "IndexedBase",
          "MatrixSymbol", "ReferenceFrame", "Point", "Manifold", "Patch", "CoordSystem", "dynamicsymbols"}


class Types(ast.NodeTransformer):
    """One or two arguments of another type with the same value: a list as a
    tuple, a range, a generator or a dict view; a tuple as a list; an int as
    Integer, Fraction or bool; a str as a Symbol and a Symbol as its str; a
    set as a frozenset; an expression as its text."""

    def __init__(self, r, heads):
        self.r, self.heads = r, heads
        self.rate = r.choice([.15, .3, .5])
        self.changes = 0

    def chance(self):
        return self.changes < 2 and self.r.random() < self.rate

    def changed(self, node):
        self.changes += 1
        return node

    def imported(self, name, line):
        self.heads[name] = line
        return ast.Name(name)

    def ints(self, items):
        out = []
        for e in items:
            h = self.heads.get(e.id, "") if isinstance(e, ast.Name) else ""
            if not h.startswith("int "):
                return None
            out.append(int(h.split()[1]))
        return out

    def visit_List(self, node):
        self.generic_visit(node)
        if not self.chance():
            return node
        how = self.r.random()
        values = self.ints(node.elts)
        if values and values == list(range(values[0], values[0] + len(values))):
            if how < .3:
                lo = node.elts[0]
                hi = self.int_head(values[-1] + 1)
                return self.changed(ast.Call(ast.Name("range"), ([hi] if values[0] == 0 else [lo, hi]), []))
        if how < .5:
            return self.changed(ast.Tuple(node.elts))
        if how < .75:
            v = ast.Name("_v")
            gen = ast.comprehension(target=ast.Name("_v", ctx=ast.Store()), iter=node, ifs=[], is_async=0)
            return self.changed(ast.GeneratorExp(elt=v, generators=[gen]))
        # dict(enumerate(l)).values(): the same items, a dict view
        d = ast.Call(ast.Name("dict"), [ast.Call(ast.Name("enumerate"), [node], [])], [])
        return self.changed(ast.Call(ast.Attribute(d, "values"), [], []))

    def int_head(self, value):
        name = f"int_{str(value).replace('-', '_')}"
        self.heads[name] = f"int {value} as {name}"
        return ast.Name(name)

    def visit_Tuple(self, node):
        self.generic_visit(node)
        if isinstance(getattr(node, "ctx", None), ast.Store) or not self.chance():
            return node
        return self.changed(ast.List(node.elts))

    def visit_Set(self, node):
        self.generic_visit(node)
        if not self.chance():
            return node
        return self.changed(ast.Call(ast.Name("frozenset"), [node], []))

    def visit_Name(self, node):
        h = self.heads.get(node.id, "")
        if not h.startswith("int ") or not self.chance():
            return node
        old = int(h.split()[1])
        how = self.r.random()
        if old in (0, 1) and how < .3:
            return self.changed(ast.Constant(bool(old)))
        if how < .65:
            f = self.imported("Integer", "class sympy.core.numbers.Integer as Integer")
        else:
            f = self.imported("Fraction", "class fractions.Fraction as Fraction")
        return self.changed(ast.Call(f, [node], []))

    def text(self, e):
        """The text sympify reads back as `e`, or None."""
        import copy

        import sympy

        e = copy.deepcopy(e)
        for n in ast.walk(e):
            if isinstance(n, (ast.Attribute, ast.Subscript, ast.Lambda, ast.Starred, ast.List, ast.Tuple,
                              ast.Dict, ast.Set, ast.Compare, ast.BoolOp)):
                return None
            if isinstance(n, ast.Name) and n.id not in sympy.__all__ \
                    and not self.heads.get(n.id, "").startswith(("int ", "float ")):
                return None
            if isinstance(n, ast.Name):
                h = self.heads.get(n.id, "")
                kind, *rest = h.split(" ") or [""]
                if kind not in ("int", "float", "class", "function", "sympy") or \
                        kind in ("class", "function") and (not rest[0].startswith("sympy.") or rest[-1] != rest[0].rsplit(".", 1)[-1]):
                    return None

        # (an expression: a symbol or a constant of sympy in it)
        if not any(isinstance(n, ast.Name) and not self.heads.get(n.id, "").startswith(("int ", "float "))
                   for n in ast.walk(e)):
            return None

        class Inline(ast.NodeTransformer):
            def visit_Name(s, n):
                h = self.heads.get(n.id, "")
                if h.startswith("int "):
                    return ast.Constant(int(h.split()[1]))
                if h.startswith("float "):
                    return ast.Constant(float(h.split()[1]))
                return n

        return ast.unparse(Inline().visit(e))

    def visit_Call(self, node):
        f = node.func
        fname = f.id if isinstance(f, ast.Name) else f.attr if isinstance(f, ast.Attribute) else None
        if fname in NAMING:
            # a Symbol given as its name, where it is an argument of another call
            if fname == "Symbol" and not node.keywords and len(node.args) == 1 \
                    and isinstance(node.args[0], ast.Constant) and getattr(node, "_arg", False) and self.chance():
                return self.changed(node.args[0])
            return node
        for a in node.args:
            if isinstance(a, ast.Call):
                a._arg = True
        self.generic_visit(node)
        for i, a in enumerate(node.args):
            if isinstance(a, ast.Constant) and isinstance(a.value, str) and a.value.isidentifier() and self.chance():
                node.args[i] = self.changed(ast.Call(self.imported("Symbol", "class sympy.core.symbol.Symbol as Symbol"), [a], []))
            elif isinstance(a, ast.BinOp) and (text := self.text(a)) and self.chance():
                node.args[i] = self.changed(ast.Constant(text))
        return node


def called(tree):
    f = tree.func if isinstance(tree, ast.Call) else None
    return ast.dump(f.attr if isinstance(f, ast.Attribute) else f) if f is not None else None


def variation(code, before, r, mode="wild"):
    """`code` changed; `before` is the example before it in the same place."""
    *heads, value = code.split("\n")
    known = {h.rsplit(" ", 1)[1]: h for h in heads}
    try:
        tree = ast.parse(value, mode="eval")
        if before and mode == "sensible":
            # (never a result given to its own function)
            if called(tree.body) == called(ast.parse(before.split("\n")[-1], mode="eval").body):
                before = None
        if before and mode == "wild" and r.random() < .15:
            # the same call on the result of the example before
            *bheads, bvalue = before.split("\n")
            prev = ast.parse(bvalue, mode="eval").body
            call = tree.body
            if isinstance(call, ast.Call) and call.args and not isinstance(prev, (ast.Tuple, ast.List)):
                call.args[0] = prev
                known.update({h.rsplit(" ", 1)[1]: h for h in bheads})
                value = ast.unparse(tree)
                if r.random() < .5:
                    return assemble(known, value)
            elif isinstance(call, ast.Attribute) or isinstance(call, ast.Call) and isinstance(call.func, ast.Attribute):
                # x.method(...) on the result before
                target = call.func if isinstance(call, ast.Call) else call
                target.value = prev
                known.update({h.rsplit(" ", 1)[1]: h for h in bheads})
                return assemble(known, ast.unparse(tree))
        vary = Types(r, known) if mode == "types" else Vary(r, known, mode)
        vary.taken = set(re.findall(r"[A-Za-z_]\w*", code))
        new = ast.fix_missing_locations(vary.visit(tree))
        if not vary.changes:
            return None
        value = ast.unparse(new)
    except (SyntaxError, ValueError, TypeError, IndexError, AttributeError):
        return None
    return assemble(known, value)


def assemble(known, value):
    try:
        used = {n.id for n in ast.walk(ast.parse(value, mode="eval")) if isinstance(n, ast.Name)}
    except SyntaxError:
        return None
    return "\n".join([h for n, h in known.items() if n in used] + [value])


def ask(job):
    module, name, code, original = job
    try:
        w = fuzz.ask_sympy(code)
    except MemoryError:
        w = None
    if isinstance(w, dict) and w.get("error") == "MemoryError":
        w = None
    return module, name, code, original, w


def recheck(codes, seed):
    env = dict(os.environ, PYTHONHASHSEED=seed)
    r = subprocess.run([sys.executable, str(HERE / "fuzz.py"), "--recheck"], env=env, text=True,
                       check=True, input=json.dumps(codes), stdout=subprocess.PIPE)
    return dict(zip(codes, json.loads(r.stdout)))


def rsympy(codes):
    with multiprocessing.pool.ThreadPool(fuzz.JOBS) as pool:
        parts = pool.map(fuzz.ask_rsympy, [codes[i::fuzz.JOBS] for i in range(fuzz.JOBS)])
    got = {}
    for i, part in enumerate(parts):
        got.update(zip(codes[i::fuzz.JOBS], part))
    return got


def main(seed, count, only, mode="wild"):
    r = random.Random(int(seed))
    start = time.time()
    by_module = collections.defaultdict(list)
    for module, name, code in seeds():
        if not only or module in only:
            by_module[module].append((name, code))
    old = {c for v in by_module.values() for _, c in v}
    modules = sorted(by_module)
    jobs, tries = {}, 0
    while len(jobs) < int(count) and tries < 20 * int(count):
        module = modules[tries % len(modules)]
        tries += 1
        items = by_module[module]
        i = r.randrange(len(items))
        name, code = items[i]
        before = items[i - 1][1] if i and items[i - 1][0] == name else None
        new = variation(code, before, r, mode)
        if new and new not in old and new not in jobs and len(new) < 3000:
            jobs[new] = (module, name, code)
    here = os.getcwd()
    with tempfile.TemporaryDirectory() as scratch:
        os.chdir(scratch)
        # (a process of its own for each: some never let Python stop them)
        import sympy  # noqa: F401 (once, not in each process)
        os.environ[fuzz.ENDLESS] = "1"
        answers = fuzz.alone(fuzz.bounded, [(ask, (m, n, c, o)) for c, (m, n, o) in jobs.items()],
                             3 * fuzz.LIM, True)
        made = {c: (m, n, o, w) for m, n, c, o, w in filter(None, answers) if w}
        taken = time.time() - start
        got = rsympy(list(made))
        found = {c: d for c in made if (d := fuzz.compare(made[c][3], got[c]))}
        # what SymPy itself changes with the hash seed does not count
        again = set()
        for s in "1234":
            todo = [c for c, d in found.items() if c not in again and (s == "1" or d[0] != "unported")]
            if todo:
                again |= {c for c, w in recheck(todo, s).items() if w and fuzz.compare(made[c][3], w)}
        # whose own example already differs
        originals = sorted({made[c][2] for c in found if c not in again})
        o_sympy = recheck(originals, "0") if originals else {}
        o_rust = rsympy(originals) if originals else {}
        bad = {o for o in originals if not o_sympy.get(o) or fuzz.compare(o_sympy[o], o_rust[o])}
        os.chdir(here)
    table = collections.defaultdict(collections.Counter)
    for c, (m, n, o, w) in made.items():
        t = table[m]
        t["compared"] += 1
        d = found.get(c)
        if d is None:
            continue
        if c in again:
            t["hash seed"] += 1
        elif o in bad:
            t["example differs"] += 1
        elif d[0] == "unported":
            t["not ported"] += 1
        else:
            t["differ"] += 1
    out = HERE.parent / "target" / f"examples_vary_{mode}_{seed}.jsonl"
    with open(out, "w") as f:
        for c, d in found.items():
            m, n, o, w = made[c]
            kind = "hash" if c in again else "example" if o in bad else "unported" if d[0] == "unported" else "differ"
            f.write(json.dumps({"module": m, "name": n, "kind": kind, "code": c, "original": o,
                                "what": d[0], "sympy": str(d[1])[:600], "rust": str(d[2])[:600]}) + "\n")
    cols = ["compared", "differ", "not ported", "example differs", "hash seed"]
    print(f"{'module':22}" + "".join(f"{k:>16}" for k in cols))
    total = collections.Counter()
    for m in sorted(table):
        total.update(table[m])
        print(f"{m:22}" + "".join(f"{table[m][k]:16}" for k in cols))
    print(f"{'all':22}" + "".join(f"{total[k]:16}" for k in cols))
    print(f"{len(made)} of {len(jobs)} variations answered by SymPy; SymPy {taken:.0f} s, "
          f"all {time.time() - start:.0f} s; details in {out}")


if __name__ == "__main__":
    args = sys.argv[1:]
    mode = "wild"
    for a in list(args):
        if a.startswith("--mode="):
            mode = a.split("=", 1)[1]
            args.remove(a)
    assert mode in ("wild", "sensible", "negative", "types"), mode
    main(args[0], args[1], set(args[2:]), mode)
