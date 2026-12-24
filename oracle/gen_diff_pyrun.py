"""Differential vectors for the interpreter that runs the Python functions and classes given to SymPy.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_pyrun.py

Writes oracle/diff/core_pyrun.json, replayed by
crates/rsympy-core/tests/diff_pyrun.rs. One op, `run`: the value of `f()` (or
the class of what it raises), for the `def f():` that the argument is the
body of. The names in NAMES are defined, and what `builtins` has.
"""

import sympy as sp
from sympy.core.cache import cached_property
from sympy.core.decorators import call_highest_priority
from sympy.core.operations import AssocOp, LatticeOp
from sympy.multipledispatch.conflict import (
    ambiguous, consistent, ordering, super_signature, supercedes)
from sympy.ntheory.continued_fraction import continued_fraction_reduce
from sympy.polys.densebasic import dmp_apply_pairs, dup_apply_pairs
from sympy.polys.densetools import dmp_lift
from sympy.polys.orderings import ProductOrder, monomial_key
from sympy.polys.puiseux import puiseux_ring
from sympy.polys import ring_series

from exprenc import value, write
from gen_diff_evaluator import run

x, y = sp.symbols("x y")
NAMES = dict(
    x=x, y=y, Symbol=sp.Symbol, Function=sp.Function, Expr=sp.Expr, Basic=sp.Basic, Integer=sp.Integer,
    Abs=sp.Abs, Add=sp.Add, S=sp.S, sin=sp.sin, cos=sp.cos, Matrix=sp.Matrix, sympify=sp.sympify,
    Subs=sp.Subs, ImmutableMatrix=sp.ImmutableMatrix, fn=sp.Function("f"),
    LatticeOp=LatticeOp, AssocOp=AssocOp, cached_property=cached_property,
    call_highest_priority=call_highest_priority, refine=sp.refine, sstr=sp.sstr, srepr=sp.srepr,
    ambiguous=ambiguous, consistent=consistent, ordering=ordering, super_signature=super_signature,
    supercedes=supercedes, puiseux_ring=puiseux_ring, QQ=sp.QQ, ZZ=sp.ZZ, QQ_I=sp.QQ_I, RR=sp.RR, CC=sp.CC, ZZ_I=sp.ZZ_I, I=sp.I, sqrt=sp.sqrt, dmp_lift=dmp_lift, Poly=sp.Poly, roots=sp.roots,
    monomial_key=monomial_key, ProductOrder=ProductOrder, dup_apply_pairs=dup_apply_pairs,
    dmp_apply_pairs=dmp_apply_pairs, continued_fraction_reduce=continued_fraction_reduce)
SERIES = "rs_mul rs_square rs_pow rs_trunc rs_series_inversion rs_nth_root rs_exp rs_log rs_sin rs_cos rs_tan rs_atan rs_is_puiseux"
NAMES |= {n: getattr(ring_series, n) for n in SERIES.split()}

# --- statements and scopes -------------------------------------------------
STATEMENTS = """
return 1
pass
a = b = 3; return a + b
a, b = 1, 2; a, b = b, a; return (a, b)
a, *b = [1, 2, 3]; return b
*a, b = (1, 2, 3); return (a, b)
(a, b), c = (1, 2), 3; return a + b + c
a, b = 1, 2, 3
a, b = [1]
a = 1; a += 2; a *= 5; a -= 1; a **= 2; return a
a = [1]; b = a; a += [2]; return b
a = (1,); b = a; a += (2,); return b
a = [1, 2, 3]; a[0] = 7; a[-1] += 1; return a
d = {}; d['k'] = 1; d['k'] += 4; return d
d = {'a': 1, 'b': 2}; del d['a']; return d
a = 1; del a; return a
return undefined
if x == y: return 1
return 1 if x == x else 2
return (1 < 2 < 3, 1 < 3 < 2, 1 is None, None is None, not 0, 1 not in [1])
return (0 or 5, 0 and 5, '' or 'x', [] and 1)
assert 1 == 2
assert 1 == 1, 'no'; return 'ok'
raise ValueError('x')
raise KeyError
return [i*j for i in range(3) for j in range(i) if i != j]
return {i: i**2 for i in range(3)}
return {i % 2 for i in range(5)}
return sum(i for i in range(5) if i % 2)
return [(i, j) for i, j in zip([1, 2], 'ab')]
i = 9; v = [i for i in range(3)]; return i
return (lambda a, b=2, *c, d=4, **e: (a, b, c, d))(1)
return (lambda a, b=2, *c, d=4: (a, b, c, d))(1, 5, 6, 7, d=8)
return (lambda **e: e)(q=1, r=x)
return (lambda a: a)()
return (lambda a: a)(1, 2)
return (lambda a: a)(b=2)
return f"{1 + 1} and {x!r} {'q'}"
return '%s-%d' % ('a', 3)
return '{} {b}'.format(1, b=x)
global q; q = 1; return q
""".strip().split("\n")
BLOCKS = [
    "for i in range(5):\n    if i == 3: break\nelse:\n    return 'none'\nreturn i",
    "for i in range(3):\n    continue\nelse:\n    return 'all'",
    "n = 0\nwhile n < 10:\n    n += 3\n    if n % 2: continue\n    n += 1\nreturn n",
    "n = 0\nwhile True:\n    n += 1\n    if n > 4: break\nreturn n",
    "out = []\nfor a, (b, c) in [(1, (2, 3)), (4, (5, 6))]:\n    out.append(a*b + c)\nreturn out",
    "try:\n    1/0\nexcept ZeroDivisionError:\n    return 'zero'",
    "try:\n    [][1]\nexcept (KeyError, IndexError) as e:\n    return type(e).__name__",
    "try:\n    raise ValueError('a')\nexcept KeyError:\n    return 1\nfinally:\n    pass",
    "a = []\ntry:\n    a.append(1)\nexcept ValueError:\n    a.append(2)\nelse:\n    a.append(3)\nfinally:\n    a.append(4)\nreturn a",
    "def g(n):\n    return 1 if n == 0 else n*g(n - 1)\nreturn g(6)",
    "def make(n):\n    def add(m):\n        return m + n\n    return add\nreturn [make(i)(10) for i in range(3)]",
    "v = [lambda: i for i in range(3)]\nreturn [g() for g in v]",
    "n = 0\ndef g():\n    nonlocal n\n    n += 1\n    return n\ng(); g()\nreturn n",
    "n = 0\ndef g():\n    n += 1\ng()",
    "def g(a, v=[]):\n    v.append(a)\n    return v\ng(1)\nreturn g(2)",
    "def g(*a, **k):\n    return len(a), sorted(k.items())\nreturn g(*[1, 2], 3, **{'z': 4})",
    "def g():\n    yield 1\n    yield from [2, 3]\n    for i in range(2):\n        yield i*x\nreturn list(g())",
    "def g(n):\n    '''Doc.'''\n    if n: return 'yes'\nreturn (g(1), g(0))",
    "def g(a, /, b, *, c): return (a, b, c)\nreturn g(1, 2, c=3)",
    "def g(a, /, b): return (a, b)\nreturn g(a=1, b=2)",
]
# --- builtins --------------------------------------------------------------
BUILTINS = """
sorted([3, 1, 2], key=lambda a: -a)
sorted(['bb', 'a', 'ccc'], key=len, reverse=True)
sorted([(1, 'b'), (0, 'z'), (1, 'a')], key=lambda t: t[0])
max([1, 5, 3], key=lambda a: -a)
min(3, 1, 2)
max([], default=7)
max([])
list(map(lambda a, b: a + b, [1, 2], [3, 4, 5]))
list(filter(None, [0, 1, '', 'a']))
list(filter(lambda a: a > 1, [1, 2, 3]))
list(zip([1, 2, 3], 'ab'))
list(enumerate('ab', 1))
list(reversed([1, 2, 3]))
any([0, 0]), all([]), any(a > 2 for a in [1, 3])
next(iter([5, 6]))
next(iter([]), 'end')
next(iter([]))
list(range(10, 0, -3))
range(1, 2, 0)
len('abc'), len([1]), len({1: 2}), len((1, 2, 3))
int('12'), int(3.9), int(True), float(2)
isinstance(x, Symbol), isinstance(x, (Function, Expr)), isinstance(1, Symbol)
getattr(x, 'name'), getattr(x, 'nope', 3), hasattr(x, 'nope')
[list(d.items()) for d in (dict(a=1), dict([(1, 2)]), dict({3: 4}, b=5))]
sum([1, 2], 10), sum([x, y])
str(1), str(x + 1), str([1, x]), repr('a')
abs(-3), abs(x)
callable(len), callable(1)
[1, 2, 3][::-1], [1, 2, 3][1:], 'abc'[-2:], (1, 2, 3)[:2]
[1, 2, 2].count(2), [1, 2].index(2), [1].index(5)
'a,b'.split(','), '-'.join(['a', 'b']), ' a '.strip(), 'aXb'.lower(), 'ab'.upper()
'abc'.startswith('a'), 'abc'.endswith('b'), 'abc'.replace('b', 'q'), 'abc'.find('c')
{1: 2}.get(1), {1: 2}.get(3), {1: 2}.get(3, 4), list({1: 2}.items()), list({1: 2}.keys())
{1, 2} | {3}
{1, 2} & {2}
{1, 2} - {2}
{1} <= {1, 2}
set([1, 1]).union({2})
""".strip().split("\n")
MUTATIONS = [
    "a = [3, 1, 2]\na.sort()\nreturn a", "a = [3, 1, 2]\na.sort(key=lambda t: -t)\nreturn a",
    "a = [1, 2, 3]\nreturn (a.pop(), a.pop(0), a)", "a = [1]\na.extend((2, 3))\na.insert(0, 0)\nreturn a",
    "a = [1, 2]\na.reverse()\na.remove(1)\nreturn a", "a = [1]\na.remove(2)", "return [].pop()",
    "a = [1]\nb = a.copy()\nb.append(2)\nreturn (a, b)",
    "d = {}\nd.setdefault('a', []).append(1)\nd.setdefault('a', []).append(2)\nreturn d",
    "d = {1: 2}\nd.update({3: 4})\nreturn (d.pop(1), d.pop(9, 0), list(d))", "return {}.pop(1)", "return {}[1]",
]
# --- classes ---------------------------------------------------------------
CLASSES = [
    "class A:\n    n = 1\n    def __init__(self, v): self.v = v\n    def get(self): return self.v + self.n\nA.n = 5\nreturn A(2).get()",
    "class A:\n    pass\nreturn A().nope",
    "class A:\n    pass\nreturn A(1)",
    "class A:\n    def f(self): return 'A'\nclass B(A):\n    def f(self): return super().f() + 'B'\nreturn B().f()",
    "class A:\n    def f(self): return 'A'\nclass B(A):\n    def f(self): return 'B' + super().f()\n"
    "class C(A):\n    def f(self): return 'C' + super().f()\nclass D(B, C):\n    pass\nreturn D().f()",
    "class A: pass\nclass B(A): pass\nclass C(A, B): pass",
    "class A:\n    @staticmethod\n    def s(a): return a\n    @classmethod\n    def c(cls): return cls.__name__\n"
    "class B(A): pass\nreturn (A.s(1), A().s(2), B.c(), B().c())",
    "class A:\n    @property\n    def p(self): return 7\nreturn A().p",
    "class A:\n    @property\n    def p(self): return 7\na = A()\na.q = 1\nreturn a.q + a.p",
    "class A:\n    def __add__(self, o): return ('add', o)\n    def __radd__(self, o): return ('radd', o)\nreturn (A() + 1, 1 + A())",
    "class A:\n    def __add__(self, o): return NotImplemented\nreturn A() + 1",
    "class A:\n    def __eq__(self, o): return True\nreturn (A() == 1, 1 == A(), A() != 1)",
    "class A: pass\na = A()\nreturn (a == a, a == A(), a != A(), a == 1)",
    "class A:\n    def __lt__(self, o): return 'lt'\nreturn (A() < 1, 1 > A())",
    "class A: pass\nreturn A() < A()",
    "class A:\n    def __getitem__(self, i):\n        if i > 2: raise IndexError\n        return i*i\nreturn (A()[2], list(A()), 4 in A())",
    "class A:\n    def __iter__(self): return iter([1, 2])\n    def __len__(self): return 5\nreturn (list(A()), len(A()), sum(A()))",
    "class A:\n    def __call__(self, a, b=2): return a*b\nreturn A()(4)",
    "class A:\n    def __getattr__(self, n): return n + '!'\nreturn A().foo",
    "class A:\n    def __str__(self): return 'S'\nreturn (str(A()), f'{A()}', '%s' % A())",
    "class A:\n    def __repr__(self): return 'R'\nreturn (str(A()), repr(A()), str([A()]))",
    "class A:\n    def __bool__(self): return False\nreturn 1 if A() else 2",
    "class A:\n    def __len__(self): return 0\nreturn not A()",
    "class A:\n    def __neg__(self): return 'neg'\n    def __abs__(self): return 'abs'\nreturn (-A(), abs(A()))",
    "class A:\n    def __new__(cls, a): return a + 1\nreturn A(2)",
    "class A: pass\nclass B(A): pass\nreturn (isinstance(B(), A), isinstance(A(), B), isinstance(1, A))",
    "class A:\n    x = 1\n    y = x + 1\n    def f(self): return x\nreturn (A.y, A().f())",
    "class A:\n    v = []\nA().v.append(1)\nreturn A.v",
    "class A:\n    n = 0\n    @cached_property\n    def p(self):\n        self.n += 1\n        return self.n\na = A()\nreturn (a.p, a.p, a.n)",
    "class A:\n    def _sympy_(self): return x + 1\nreturn (sympify(A()), y + A(), A() == x + 1)",
    "class A:\n    def __float__(self): return 1.5\nreturn sympify(A())",
    "class A: pass\nreturn (Basic() == A(), A() == Basic(), x == A(), Symbol == A())",
]
# --- classes derived from SymPy's ------------------------------------------
DERIVED = [
    "class F(Function):\n    pass\nreturn (F(x).args, F(x).func == F, F(x) == F(x), F(x) == F(y), str(F(x, y)))",
    "class F(Function):\n    @classmethod\n    def eval(cls, a):\n        if a == 0: return S.One\nreturn (F(0), F(1).args, F(x).args)",
    "class F(Function):\n    @classmethod\n    def eval(cls, a): pass\nreturn F(1, 2)",
    "class F(Function):\n    nargs = (3, 1, 1)\nclass G(F):\n    pass\nclass H(G):\n    nargs = None\n"
    "return (F.nargs, G.nargs, H.nargs, F(x).nargs, G(x).nargs, H(x, y).nargs, F(x) == F(x))",
    "class F(Function):\n    nargs = 2\nreturn F(x)",
    "class F(Function):\n    @classmethod\n    def eval(cls, *a): return S(len(a))\nreturn (F.nargs, F(x, y), F())",
    "class F(Function):\n    @classmethod\n    def eval(cls, a): pass\nclass G(Abs): pass\nreturn (F.nargs, F(x).nargs, G.nargs)",
    "class F(Abs):\n    def _sympystr(self, p): return 'F<%s>' % p._print(self.args[0])\nreturn (F(-3), F(x + 1).args, sstr(F(x + 1)))",
    "class F(Abs):\n    def _sympyrepr(self, p): return 'F<%s>' % p._print(self.args[0])\nreturn srepr(F(x + 1))",
    "class F(Abs):\n    pass\nreturn F(x, y)",
    "class E(Expr):\n    pass\nreturn (E(1, x).args, E() == E(), E(x) == E(x), E(x) == x, x == 1)",
    "class E(Expr):\n    def _eval_refine(self, a): return S.One\nreturn refine(E(x))",
    "class E(Expr):\n    pass\nreturn refine(E(Abs(x))).args",
    "class J(LatticeOp):\n    zero = Integer(0)\n    identity = Integer(1)\n"
    "return (J(2, 0), J(), J(4), J(1, 4, 2, 3, 1).args, str(J(5, 4)), J(J(2, 3), 4) == J(2, J(3, 4)), list(J.make_args(7)))",
    "class J(LatticeOp):\n    zero = Integer(0)\n    identity = Integer(1)\nreturn J(0, object)",
    "class M(AssocOp):\n    identity = S.One\n"
    "return (M(x, M(y, 2)).args, M(), M(x), M(x, 1), M(M(x, y), 3, evaluate=False).args[1])",
    "class H(Integer):\n    _op_priority = 20.0\n    def __new__(cls):\n        o = Expr.__new__(cls)\n        o.p = 1\n        return o\n"
    "    @call_highest_priority('__rmul__')\n    def __mul__(self, o): return 'mul'\n"
    "    @call_highest_priority('__mul__')\n    def __rmul__(self, o): return 'rmul'\nreturn (H()*x, x*H(), H()*H())",
    "class H(Integer):\n    _op_priority = 5.0\n    def __new__(cls):\n        o = Expr.__new__(cls)\n        o.p = -1\n        return o\n"
    "    @call_highest_priority('__rmul__')\n    def __mul__(self, o): return 'mul'\n"
    "    @call_highest_priority('__radd__')\n    def __add__(self, o): return 'add'\nreturn (H()*x, x*H(), x + H(), H() + x)",
    "return Matrix(2, 2, lambda i, j: i + 2*j).applyfunc(lambda e: e + x).tolist()",
    "return (sin(x) + cos(x)).replace(lambda e: e.func == sin, lambda e: e.args[0])",
]
CONFLICT = [
    "class A: pass\nclass B(A): pass\nclass C: pass\n" + r for r in [
        "return (supercedes([B], [A]), supercedes([A], [B]), supercedes([B, A], [A, A]), supercedes([A], [A, A]))",
        "return (consistent([A], [A]), consistent([A, B], [B, A]), consistent([A, C], [C, A]), consistent([int], [float]))",
        "return (ambiguous([A, B], [B, A]), ambiguous([A], [B]), ambiguous([A, A], [B, B]))",
        "v = super_signature([[A, B], [B, A]])\nreturn (v[0] == B, v[1] == B)",
        "v = ordering([[A, A], [A, B], [B, B], [A, C]])\nreturn [[c.__name__ for c in s] for s in v]",
        "v = ordering([(int,), (object,), (bool,)])\nreturn [s[0].__name__ for s in v]",
    ]]

# --- Puiseux series --------------------------------------------------------
TERMS = [
    "x", "x**2 + 1", "x**QQ(1, 2)", "x**QQ(1, 3) + x", "x**QQ(-1, 2) + 2", "x**QQ(2, 3)*y + y**2/3",
    "x**-2 + x**QQ(1, 6) - 5", "x**2*y**QQ(3, 4)", "0*x", "0*x + QQ(3, 2)", "x**QQ(5, 2) - x**QQ(1, 2)", "x**4 + x**2*y**6",
]
ATTRIBUTES = [
    "(str(a), a == a, a.is_term, len(a.terms()), bool(a.poly))", "(a.poly.as_expr(), a.monom, a.ns)", "a.as_expr()",
    "str(a.to_dict())", "str(-a)", "(str(a.diff(x)), str(a.diff(y)))", "str(a**2)", "str(a**3 + 1)", "str(1 - a*QQ(2, 3))",
    "str(a/3)", "[str(m) for m in a]", "str(1/a)", "str(a**-2)", "str(a**QQ(1, 2))", "str(a**QQ(-2, 3))", "str(a**0)",
]
PAIRS = ["str(a + b)", "str(a - b)", "str(a*b)", "a == b", "str(a/b)"]
RING_SERIES = [
    "rs_mul(a, b, x, 3)", "rs_square(a, x, 2)", "rs_pow(a, 3, x, 2)", "rs_trunc(a, x, 1)", "rs_exp(b, x, 2)", "rs_sin(b, x, 2)",
    "rs_cos(b, x, 2)", "rs_tan(b, x, 2)", "rs_atan(b, x, 2)", "rs_log(1 + b, x, 2)", "rs_series_inversion(1 + b, x, 2)",
    "rs_nth_root(1 + b, 3, x, 2)", "rs_nth_root(b, 2, x, 3)", "rs_is_puiseux(b, x)", "rs_is_puiseux(a, x)",
]
RING = "R, x, y = puiseux_ring('x, y', QQ)\n"
PUISEUX = [
    RING + f"a = {a}\nreturn {what}" for a in TERMS for what in ATTRIBUTES] + [
    RING + f"a, b = {a}, {b}\nreturn {what}" for a in TERMS for b in TERMS[::2] for what in PAIRS] + [
    RING + f"a, b = {a}, {b}\nreturn str({what})" for a, b in [
        ("x + 1", "x**QQ(1, 2)"), ("x**QQ(1, 3) + 2*x", "x + x**QQ(3, 2)"), ("x**-1 + y", "x**QQ(2, 3)*y"),
        ("x**QQ(1, 2)*y**QQ(1, 2) + y", "x**2 + x*y")] for what in RING_SERIES] + [
    RING + "return " + r for r in [
        "(str(R), R.ngens, R.zero_monom, str(R.zero), str(R.one), str(R.from_int(3)), str(R(2)), R.index(y))",
        "str(R({(QQ(1, 2), 0): 3, (1, 2): QQ(1, 3)}))", "str(R.from_dict({(QQ(1, 2), 0): QQ(3)}))", "R.index(x**2)",
        "x/0", "(x + 1)**-1", "(x + y)/(x + 1)", "str(x + 1.5)", "x**y", "(x == 1, R(1) == 1, R(0) == 0, x == None)",
        "(str(1/x), str(2/x**QQ(1, 2)), str(3 - x))", "x + puiseux_ring('x', QQ)[1]", "x*puiseux_ring('x', QQ)[1]"]] + [
    "R, x, y = puiseux_ring('x, y', ZZ)\nreturn " + r for r in [
        "str(R)", "str(x + 2)", "str(3*x**QQ(1, 2)*2)", "str((x + y)**2 - 1)", "x == R.gens[0]"]]
# --- functions given to the polynomials ------------------------------------
GIVEN = [
    "dup_apply_pairs([1, 2, 3], [4, 5], lambda a, b: a - b, (), ZZ)", "dup_apply_pairs([1, 2], [1, 3], lambda a, b, c: c*(a - b), (2,), ZZ)",
    "dup_apply_pairs([1, 2], [1, 2], lambda a, b: a - b, (), ZZ)", "dmp_apply_pairs([[1], [2, 3]], [[4, 5]], lambda a, b: a*b, (), 1, ZZ)",
    "dmp_apply_pairs([[1], [2]], [[1], [2]], lambda a, b: a - b, (), 1, ZZ)",
    "dmp_apply_pairs([[[1]], [[2], [3]]], [[[1]]], lambda a, b: a + b, (), 2, ZZ)",
    "sorted([x*y, x**2, y**3, S(1), x + y**2], key=monomial_key('grlex', [y, x]))",
    "sorted([x*y, x**2, y**3, S(1), x + y**2], key=monomial_key('ilex', [x, y]))", "monomial_key('grevlex', [x])(sin(y))",
    "ProductOrder((monomial_key('grlex'), lambda m: m[1:]), (monomial_key('lex'), lambda m: m[:1]))((1, 2, 3))",
    "roots(x**4 - 5*x**2 + 4, x, predicate=lambda r: r > 0)", "roots(x**2 + 1, x, predicate=lambda r: r.is_real)",
    "roots((x - 1)**2*(x + 2), x, multiple=True, predicate=lambda r: r.is_negative)",
    "str(Poly(x**2 + 20*x + 400).termwise(lambda k, c: c//10**(2 - k[0])))", "str(Poly(x*y + y).termwise(lambda k, c: ((k[1], k[0]), c + 1)))",
    "Poly(x*y + y).termwise(lambda k, c: ((0, 0), c))", "str(Poly(x**2 + x).termwise(lambda k, c: 0))",
    "Poly(x**2*y + x*y**3 + 1).monoms(order=lambda m: (m[1], m[0]))", "Poly(x**2*y + x*y**3 + 2).LC(order=lambda m: -m[1])",
    "Poly(x**2*y + 3*x*y**3 + 2).terms(order=lambda m: m[1] - m[0])",
    "continued_fraction_reduce([[2*Symbol('s', positive=True, integer=True)]])", "continued_fraction_reduce([1, [2, 1]])",
    # numbers of ZZ_I and QQ_I, and ANPs
    "[repr(QQ_I(3, 4)), str(QQ_I(3, 4)), repr(ZZ_I(3, -4)), str(ZZ_I(0, 1)), str([ZZ_I(2, 0), QQ_I(QQ(1, 2), 3)])]",
    "[repr(ZZ_I(3, 4)._get_xy(v)) for v in [S.Pi, 2, 2*I, ZZ_I(5, 6), S(1)/2, QQ(3)]]",
    "[repr(QQ_I(3, 4)._get_xy(v)) for v in [S.Pi, 2, 2*I, ZZ_I(5, 6), S(1)/2, QQ(1, 3)]]",
    "[repr(ZZ_I.convert(K.from_sympy(v), K)) for K in [QQ.algebraic_field(I)] for v in [S(2), 3*I - 1, S(0)]]",
    "[repr(QQ_I.convert(K.from_sympy(v), K)) for K in [QQ.algebraic_field(I)] for v in [S(2), 3*I/2 - 1, S(0)]]",
    "ZZ_I.convert(QQ.algebraic_field(I).from_sympy(I/2), QQ.algebraic_field(I))",
    "QQ_I.convert(QQ.algebraic_field(sqrt(2)).from_sympy(S(2)), QQ.algebraic_field(sqrt(2)))",
    "[repr(k.convert(QQ.algebraic_field(sqrt(2)).from_sympy(S(3)))) for k in [ZZ, QQ, ZZ_I, QQ_I]]",
    "ZZ_I.convert(QQ.algebraic_field(I).from_sympy(I))", "QQ_I.convert(QQ.algebraic_field(I).from_sympy(I/2))",
    "[str(k.convert(QQ.algebraic_field(sqrt(2)).from_sympy(S(3)/2))) for k in [QQ, QQ_I]]",
    "RR.convert(QQ.algebraic_field(sqrt(2)).from_sympy(sqrt(2)))",
    "QQ.convert(QQ.algebraic_field(sqrt(2)).from_sympy(sqrt(2)))", "ZZ.convert(QQ.algebraic_field(I).from_sympy(S(1)/2))",
    "[str(c) for c in dmp_lift([QQ.algebraic_field(I).from_sympy(v) for v in [S(1), I + 1, 3*I/2]], 0, QQ.algebraic_field(I))]",
    "str(Poly(x**2 + x).diff(x, evaluate=False))", "str(Poly(x**2*y + x).diff(x, (y, 2), evaluate=False))",
    "str(Poly(x**2 + x).diff(x, evaluate=False).doit())", "Poly(x**2*y + x).diff(evaluate=False)",
    "continued_fraction_reduce([x, y])", "continued_fraction_reduce([Symbol('p', positive=True), [1]])",
]


# --- classes derived from Integer inside expressions, functions with their own
# eval, Subs of a function by a class, derivatives of matrices ---------------
LOWER = """class Lower(Integer):
    _op_priority = 5.0
    def __new__(cls, *args, **kwargs):
        obj = Expr.__new__(cls)
        obj.p = 1
        return obj
l = Lower()
return """
HELD = [LOWER + e for e in [
    "[l == 1, 1 == l, l == S(1), l != 2, l == S(3), l == x]",
    "type(x**l).__name__", "len((x**l).args)", "(x**l).args[0]", "(x**l).args[1] == l", "(l**x).args[1]",
    "(l - x).args[0] == l", "-(l - x)", "type(l - x).__name__", "type((l - x).args[0]).__name__",
]] + ["return " + e for e in [
    "Function('g', eval=classmethod(lambda cls, a: a if a.is_Number else None))(3)",
    "str(Function('g', eval=classmethod(lambda cls, a: a if a.is_Number else None))(x))",
    "Function('g', eval=classmethod(lambda cls, a: 2*a))(x)",
    "Function('g', fdiff=lambda self, i: cos(self.args[0]))(x).diff(x)",
    "Function('g', fdiff=lambda self, i: cos(self.args[0]))(x**2).diff(x)",
    "Subs(fn(fn(x)).diff(x), fn, cos).doit()", "Subs(fn(x).diff(x), fn, sin).doit()", "Subs(fn(x) + fn(y), fn, cos).doit()",
    "Subs(fn(x)*x, fn, fn).doit()", "Subs(sin(x).diff(x, evaluate=False), sin, cos).doit()",
    "str(Matrix([[x, y], [x*y, 1]]).diff(Matrix([[x, y]])))", "str(ImmutableMatrix([x, y]).diff([[x, y]]))",
    "type(Matrix([[x, y]]).diff(Matrix([[x, y]]))).__name__", "type(ImmutableMatrix([[x, y]]).diff([[x, y]])).__name__",
    "str(Matrix([[x**2, y]]).diff(x, evaluate=False))", "type(Matrix([[x**2, y]]).diff(x, evaluate=False)).__name__",
    "str(Matrix([[x**2, y]]).diff((x, 2)))", "str(Matrix([[x**2, x*y]]).diff(x, Matrix([x, y])))",
]]


def bodies():
    yield from (s.replace("; ", "\n") for s in STATEMENTS)
    yield from BLOCKS
    yield from ("return " + b for b in BUILTINS)
    yield from MUTATIONS + CLASSES + DERIVED + CONFLICT + PUISEUX + HELD
    yield from ("return " + b for b in GIVEN)


def execute(body):
    source = "def f():\n" + "\n".join("    " + line for line in body.split("\n"))
    names = dict(NAMES)
    exec(source, names)
    return names["f"]()


def main():
    vectors = []
    for body in bodies():
        v = run("run", [value(body)], {}, lambda: execute(body))
        if v is None:
            print("not encodable:", body.replace("\n", "; ")[:100])
        else:
            vectors.append(v)
    write("pyrun", vectors, __doc__.split("\n\n")[0])


if __name__ == "__main__":
    main()
