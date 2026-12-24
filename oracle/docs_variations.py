"""Compares rsympy with SymPy on variations of the docstring examples.

    cargo build --release -p rsympy --example ask
    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/docs_variations.py SEED N [MODULE ...]

makes N variations of the expressions in the docstrings of these modules, each
with what the lines before assign put in its place: other small numbers, symbols
and assumptions swapped, sin for cos and the like. The same seed and modules give the same ones. The answers are
compared, and printed, as `fuzz.py` does it; that nothing here must pass and
that a difference is a bug to fix and keep as a vector holds here too.
"""

import ast
import collections
import copy
import doctest
import importlib
import multiprocessing
import os
import pkgutil
import random
import re
import sys
import tempfile

import docs_examples
import fuzz

LONGEST = 1500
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


def lines(examples, known):
    """The lines for sympify that these examples give, each behind the lines
    for what they import (see `fuzz.imported`)."""
    names, unknown, imports = {}, set(), {}

    def shown(value, used):
        head = [f"{imports[n]} as {n}" for n in sorted(used & set(imports))]
        head += [docs_examples.importable("builtins", n) + f" as {n}" for n in sorted(used & TYPES - set(imports))]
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
                          and (path := docs_examples.importable(node.module, a.name))):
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


def problems(prefixes):
    import sympy

    known = {}
    exec("from sympy import *", known)
    known = set(known) | TYPES | {"abs", "len", "max", "min", "round", "sorted", "sum"}
    finder = doctest.DocTestFinder(exclude_empty=True)
    seen, out = set(), []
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
            for code in lines(test.examples, known):
                if code not in seen and "init_printing" not in code:
                    seen.add(code)
                    out.append((test.name, code))
    return out


def ask(job):
    name, code = job
    return name, code, fuzz.ask_sympy(code)


FUNCTIONS = ["sin", "cos", "tan", "exp", "log", "sqrt", "sinh", "cosh", "Abs", "gamma"]
OTHERS = {-1: [0, 1, 2], 0: [1, 2, 3], 1: [0, 2, 3], 2: [1, 3, 4], 3: [1, 2, 4, 5]}
FACTS = ["positive", "real", "integer", "negative", "nonzero"]


class Vary(ast.NodeTransformer):
    def __init__(self, r, heads):
        self.r, self.heads = r, heads
        self.symbols = {}
        self.rate = r.choice([.15, .3, .6])

    def chance(self, p=1):
        return self.r.random() < p * self.rate

    def visit_Name(self, node):
        if node.id in self.heads and self.heads[node.id].startswith("int ") and self.chance():
            old = int(self.heads[node.id].split()[1])
            new = self.r.choice(OTHERS.get(old) or [old - 1, old + 1, old + 2, 2 * old])
            name = f"int_{str(new).replace('-', '_')}"
            self.heads[name] = f"int {new} as {name}"
            return ast.Name(name)
        if node.id in FUNCTIONS and self.chance(.5):
            return ast.Name(self.r.choice(FUNCTIONS))
        return node

    def visit_Call(self, node):
        self.generic_visit(node)
        if (isinstance(node.func, ast.Name) and node.func.id == "Symbol" and len(node.args) == 1
                and isinstance(node.args[0], ast.Constant)):
            # (the same symbol everywhere)
            key = ast.dump(node)
            if key not in self.symbols:
                new = node
                if not node.keywords and self.chance(.5):
                    new = ast.Call(node.func, node.args,
                                   [ast.keyword(self.r.choice(FACTS), ast.Constant(True))])
                self.symbols[key] = new
            return self.symbols[key]
        return node

    def visit_BinOp(self, node):
        self.generic_visit(node)
        if self.chance(.2) and isinstance(node.op, (ast.Add, ast.Sub, ast.Mult)):
            node.op = self.r.choice([ast.Add(), ast.Sub(), ast.Mult()])
        return node


def variation(code, r):
    *heads, value = code.split("\n")
    known = {h.rsplit(" ", 1)[1]: h for h in heads}
    try:
        value = ast.unparse(Vary(r, known).visit(ast.parse(value, mode="eval")))
    except (SyntaxError, ValueError):
        return None
    used = {n.id for n in ast.walk(ast.parse(value, mode="eval")) if isinstance(n, ast.Name)}
    return "\n".join([h for n, h in known.items() if n in used] + [value])


def main(seed, count, prefixes):
    r = random.Random(int(seed))
    examples = problems(prefixes or ["sympy"])
    old = {c for _, c in examples}
    jobs = collections.OrderedDict()
    for _ in range(int(count) * 4):
        if len(jobs) == int(count):
            break
        name, code = r.choice(examples)
        new = variation(code, r)
        if new and new not in old:
            jobs.setdefault(new, name)
    here = os.getcwd()
    with tempfile.TemporaryDirectory() as scratch:
        os.chdir(scratch)
        with multiprocessing.Pool(fuzz.JOBS, maxtasksperchild=200) as pool:
            made = {c: (n, w) for n, c, w in
                    pool.imap(ask, [(n, c) for c, n in jobs.items()], chunksize=5) if w}
        fuzz.report(made, len(jobs))
        os.chdir(here)


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2], sys.argv[3:])
