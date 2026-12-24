"""Python statements as single lines for `sympify`: every name replaced by
what it was assigned (`gen_diff_polydocs.py`)."""

import ast
import copy
import importlib
import re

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
