"""Compares rsympy with SymPy on variations of the docstring examples.

    cargo build --release -p rsympy --example ask
    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/docs_variations.py SEED N [MODULE ...]

makes N variations of the examples that `docs_examples.py` takes from these
modules: other small numbers, symbols and assumptions swapped, sin for cos and
the like. The same seed and modules give the same ones. The answers are
compared, and printed, as `fuzz.py` does it; that nothing here must pass and
that a difference is a bug to fix and keep as a vector holds here too.
"""

import ast
import collections
import multiprocessing
import os
import random
import sys
import tempfile

import docs_examples
import fuzz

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
    examples = docs_examples.problems(prefixes or ["sympy"])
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
                    pool.imap(docs_examples.ask, [(n, c) for c, n in jobs.items()], chunksize=5) if w}
        fuzz.report(made, len(jobs))
        os.chdir(here)


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2], sys.argv[3:])
