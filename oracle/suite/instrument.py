"""Rewrites SymPy's test files as they are imported, so that every SymPy
operation the test's own code makes goes through the recorder.

`f(a)` becomes `_rec_.c(f)(a)`, `o.m(a)` becomes `_rec_.m(o, 'm')(a)`,
`a + b` becomes `_rec_.b('+', a, b)`, and so on. Nothing on disk changes,
and the recorder object decides at run time what is an event.
"""

import ast
import importlib.machinery
import sys

import pysource

REC = "_rec_"

BINOPS = {
    ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.Div: "/", ast.Mod: "%",
    ast.Pow: "**", ast.FloorDiv: "//", ast.MatMult: "@", ast.LShift: "<<",
    ast.RShift: ">>", ast.BitOr: "|", ast.BitXor: "^", ast.BitAnd: "&",
}
UNARY = {ast.USub: "-", ast.UAdd: "+", ast.Invert: "~"}
COMPARE = {
    ast.Eq: "==", ast.NotEq: "!=", ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">",
    ast.GtE: ">=", ast.Is: "is", ast.IsNot: "is not", ast.In: "in",
    ast.NotIn: "not in",
}
# These look at the frame that calls them.
FRAME = {"super", "locals", "globals", "vars", "dir", "eval", "exec"}


def _rec(name, *args):
    return ast.Call(
        ast.Attribute(ast.Name(REC, ast.Load()), name, ast.Load()), list(args), [])


def _str(s):
    return ast.Constant(s)


class Instrument(ast.NodeTransformer):
    def __init__(self):
        self.classes = 0
        self.sources = []  # of the functions, lambdas and classes

    def _source(self, node):
        self.sources.append(pysource.clean(node))
        return ast.Constant(len(self.sources) - 1)

    def _known(self, name, k):
        """The innermost decorator, which only takes note of what it gets."""
        return ast.Call(ast.Attribute(ast.Name(REC, ast.Load()), name, ast.Load()),
                        [ast.Name("__name__", ast.Load()), k], [])

    def visit(self, node):
        new = super().visit(node)
        if isinstance(new, ast.AST) and new is not node and hasattr(node, "lineno"):
            ast.copy_location(new, node)
        return new

    def visit_ClassDef(self, node):
        k = self._source(node)
        self.classes += 1
        self.generic_visit(node)
        self.classes -= 1
        node.decorator_list.append(self._known("class_", k))
        return node

    def visit_arg(self, node):
        return node  # annotations

    def visit_AnnAssign(self, node):
        if node.value is not None:
            node.value = self.visit(node.value)
        return node

    def visit_FunctionDef(self, node):
        k = self._source(node)
        node.args = self.visit(node.args)
        node.body = [self.visit(s) for s in node.body]
        node.decorator_list = [self.visit(d) for d in node.decorator_list]
        node.decorator_list.append(self._known("function_", k))
        return node

    def visit_Lambda(self, node):
        k = self._source(node)
        node = self.generic_visit(node)
        return ast.Call(self._known("function_", k), [node], [])

    def _mangled(self, name):
        return self.classes and name.startswith("__") and not name.endswith("__")

    def visit_Call(self, node):
        f = node.func
        args = [self.visit(a) for a in node.args]
        kw = [self.visit(k) for k in node.keywords]
        if isinstance(f, ast.Name) and f.id in FRAME:
            return ast.Call(f, args, kw)
        if isinstance(f, ast.Attribute):
            if self._mangled(f.attr) or (
                    isinstance(f.value, ast.Call) and isinstance(f.value.func, ast.Name)
                    and f.value.func.id == "super"):
                f.value = self.visit(f.value)
                return ast.Call(f, args, kw)
            return ast.Call(_rec("m", self.visit(f.value), _str(f.attr)), args, kw)
        return ast.Call(_rec("c", self.visit(f)), args, kw)

    def visit_Attribute(self, node):
        node.value = self.visit(node.value)
        if not isinstance(node.ctx, ast.Load) or self._mangled(node.attr):
            return node
        return _rec("a", node.value, _str(node.attr))

    def visit_Slice(self, node):
        part = lambda n: ast.Constant(None) if n is None else self.visit(n)  # noqa: E731
        return ast.Call(ast.Attribute(ast.Name(REC, ast.Load()), "slice", ast.Load()),
                        [part(node.lower), part(node.upper), part(node.step)], [])

    def visit_Subscript(self, node):
        if not isinstance(node.ctx, ast.Load):
            node.value = self.visit(node.value)
            return node
        return _rec("s", self.visit(node.value), self.visit(node.slice))

    def visit_BinOp(self, node):
        if isinstance(node.left, ast.Constant) and isinstance(node.right, ast.Constant):
            return node
        return _rec("b", _str(BINOPS[type(node.op)]),
                    self.visit(node.left), self.visit(node.right))

    def visit_UnaryOp(self, node):
        if isinstance(node.op, ast.Not):
            node.operand = _rec("t", self.visit(node.operand))
            return node
        if isinstance(node.operand, ast.Constant):
            return node
        return _rec("u", _str(UNARY[type(node.op)]), self.visit(node.operand))

    def visit_Compare(self, node):
        left = self.visit(node.left)
        rights = [self.visit(c) for c in node.comparators]
        ops = [_str(COMPARE[type(o)]) for o in node.ops]
        if len(ops) == 1:
            return _rec("cmp", ops[0], left, rights[0])
        thunks = [ast.Lambda(
            ast.arguments(posonlyargs=[], args=[], kwonlyargs=[], kw_defaults=[],
                          defaults=[]), r) for r in rights]
        return _rec("chain", left, *(ast.Tuple([o, t], ast.Load())
                                     for o, t in zip(ops, thunks)))

    def visit_AugAssign(self, node):
        value = self.visit(node.value)
        if isinstance(node.target, ast.Name):
            return ast.Assign(
                [node.target],
                _rec("ib", _str(BINOPS[type(node.op)]),
                     ast.Name(node.target.id, ast.Load()), value))
        node.value = value
        return node

    def visit_Assign(self, node):
        value = self.visit(node.value)
        if len(node.targets) == 1 and isinstance(node.targets[0], ast.Subscript):
            t = node.targets[0]
            return ast.Expr(_rec("setitem", self.visit(t.value), self.visit(t.slice), value))
        node.targets = [self.visit(t) for t in node.targets]
        node.value = value
        return node

    def visit_Assert(self, node):
        node.test = _rec("t", self.visit(node.test))
        return node

    def visit_For(self, node):
        node = self.generic_visit(node)
        node.iter = _rec("it", node.iter)
        return node

    def visit_comprehension(self, node):
        node = self.generic_visit(node)
        node.iter = _rec("it", node.iter)
        return node

    def visit_JoinedStr(self, node):
        return node

    def visit_Match(self, node):
        node.subject = self.visit(node.subject)
        for case in node.cases:
            case.body = [self.visit(s) for s in case.body]
        return node


class _Loader(importlib.machinery.SourceFileLoader):
    recorder = None

    def get_code(self, fullname):
        # never the cached bytecode of the file as it is
        path = self.get_filename(fullname)
        return self.source_to_code(self.get_data(path), path)

    def source_to_code(self, data, path, *, _optimize=-1):
        work = Instrument()
        tree = work.visit(ast.parse(data, path))
        self.recorder.sources[self.name] = work.sources
        return compile(ast.fix_missing_locations(tree), path, "exec",
                       dont_inherit=True, optimize=_optimize)

    def exec_module(self, module):
        module.__dict__[REC] = self.recorder
        super().exec_module(module)


class _Finder(importlib.machinery.PathFinder):
    @classmethod
    def find_spec(cls, fullname, path=None, target=None):
        parts = fullname.split(".")
        if parts[0] != "sympy" or "tests" not in parts[:-1]:
            return None
        spec = super().find_spec(fullname, path, target)
        if spec is None or not (spec.origin or "").endswith(".py"):
            return None
        spec.loader = _Loader(fullname, spec.origin)
        spec.cached = None
        return spec


def install(recorder):
    _Loader.recorder = recorder
    sys.meta_path.insert(0, _Finder)
