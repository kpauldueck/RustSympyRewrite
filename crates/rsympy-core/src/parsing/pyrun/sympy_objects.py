# Objects of SymPy to which code around it adds something, or gives functions
# of its own. `library.rs` runs this file and takes the names from it.
import re
from collections import OrderedDict
from functools import wraps
from sympy import *
from sympy.combinatorics import Permutation
from sympy.matrices.expressions.matexpr import MatrixExpr
from sympy.core.alphabets import greeks
from sympy.utilities.exceptions import sympy_deprecation_warning
from sympy.multipledispatch.dispatcher import Dispatcher, ambiguity_register_error_ignore_dup


# sympy.core.power
power = Dispatcher("power")
power.add((object, object), Pow)


# sympy.core.containers
class MutableSet:
    # (what collections.abc.MutableSet adds)
    def _from_iterable(self, it):
        return type(self)(it)

    def __le__(self, other):
        return len(self) <= len(other) and all(elem in other for elem in self)

    def __lt__(self, other):
        return len(self) < len(other) and self.__le__(other)

    def __ge__(self, other):
        return len(self) >= len(other) and all(elem in self for elem in other)

    def __gt__(self, other):
        return len(self) > len(other) and self.__ge__(other)

    def __eq__(self, other):
        return len(self) == len(other) and self.__le__(other)

    def __and__(self, other):
        return self._from_iterable(value for value in other if value in self)

    def __or__(self, other):
        return self._from_iterable([e for s in (self, other) for e in s])

    def __sub__(self, other):
        return self._from_iterable(value for value in self if value not in other)

    def __xor__(self, other):
        return (self - other) | (other - self)

    def isdisjoint(self, other):
        return not any(value in self for value in other)

    def remove(self, value):
        if value not in self:
            raise KeyError(value)
        self.discard(value)

    def clear(self):
        while len(self):
            self.pop()


class OrderedSet(MutableSet):
    def __init__(self, iterable=None):
        if iterable:
            self.map = OrderedDict((item, None) for item in iterable)
        else:
            self.map = OrderedDict()

    def __len__(self):
        return len(self.map)

    def __contains__(self, key):
        return key in self.map

    def add(self, key):
        self.map[key] = None

    def discard(self, key):
        self.map.pop(key)

    def pop(self, last=True):
        return self.map.popitem(last=last)[0]

    def __iter__(self):
        yield from self.map.keys()

    def __repr__(self):
        if not self.map:
            return '%s()' % (self.__class__.__name__,)
        return '%s(%r)' % (self.__class__.__name__, list(self.map.keys()))

    def intersection(self, other):
        return self.__class__([val for val in self if val in other])

    def difference(self, other):
        return self.__class__([val for val in self if val not in other])

    def update(self, iterable):
        for val in iterable:
            self.add(val)


# sympy.core.operations
class AssocOpDispatcher:
    def __init__(self, name, doc=None):
        self.name = name
        self.doc = doc
        self.handlerattr = "_%s_handler" % name
        self._dispatcher = Dispatcher(name)

    def __repr__(self):
        return "<dispatched %s>" % self.name

    def _handlergetter(self, arg):
        # (Expr and MatrixExpr have these two)
        if type(arg).__module__.startswith("sympy.") and self.name in ("add", "mul"):
            if isinstance(arg, MatrixExpr):
                return MatAdd if self.name == "add" else MatMul
            if isinstance(arg, Expr):
                return Add if self.name == "add" else Mul
        return getattr(arg, self.handlerattr)

    def register_handlerclass(self, classes, typ, on_ambiguity=ambiguity_register_error_ignore_dup):
        if not len(classes) == 2:
            raise RuntimeError(
                "Only binary dispatch is supported, but got %s types: <%s>." % (
                len(classes), ", ".join(c.__name__ for c in classes)))
        if len(set(classes)) == 1:
            raise RuntimeError("Duplicate types <%s> cannot be dispatched." %
                ", ".join(c.__name__ for c in classes))
        self._dispatcher.add(tuple(classes), typ, on_ambiguity=on_ambiguity)
        self._dispatcher.add(tuple(reversed(classes)), typ, on_ambiguity=on_ambiguity)

    def __call__(self, *args, _sympify=True, **kwargs):
        if _sympify:
            args = tuple(map(sympify, args))
        # (SymPy goes through a set of classes, in the order of their places)
        handlers = []
        for arg in args:
            handler = self._handlergetter(arg)
            if handler not in handlers:
                handlers.append(handler)
        return self.dispatch(handlers)(*args, **kwargs)

    def dispatch(self, handlers):
        handler = None
        for typ in handlers:
            if not isinstance(typ, type):
                raise RuntimeError("Handler {!r} is not a type.".format(typ))
            if handler is None:
                handler = typ
                continue
            before = handler
            handler = self._dispatcher.dispatch(before, typ)
            if not isinstance(handler, type):
                raise RuntimeError(
                    "Dispatcher for {!r} and {!r} must return a type, but got {!r}".format(
                    before, typ, handler))
        return handler


add = AssocOpDispatcher("add")
mul = AssocOpDispatcher("mul")


# sympy.core.decorators
def _sympifyit(arg, retval=None):
    def deco(func):
        if retval is None:
            @wraps(func)
            def wrapper(a, b):
                return func(a, sympify(b, strict=True))
        else:
            @wraps(func)
            def wrapper(a, b):
                try:
                    if not hasattr(b, "_op_priority"):
                        b = sympify(b, strict=True)
                    return func(a, b)
                except SympifyError:
                    return retval
        return wrapper
    return deco


# sympy.utilities.memoization
def recurrence_memo(initial):
    cache = initial

    def decorator(f):
        @wraps(f)
        def g(n):
            L = len(cache)
            if n < L:
                return cache[n]
            for i in range(L, n + 1):
                cache.append(f(i, cache))
            return cache[-1]
        g.cache_length = lambda: len(cache)
        g.fetch_item = lambda x: cache[x]
        return g
    return decorator


def assoc_recurrence_memo(base_seq):
    cache = []

    def decorator(f):
        @wraps(f)
        def g(n, m):
            L = len(cache)
            if n < L:
                return cache[n][m]
            for i in range(L, n + 1):
                F_i_cache = [base_seq(i)]
                cache.append(F_i_cache)
                for j in range(1, i + 1):
                    F_i_cache.append(f(i, j, cache))
            return cache[n][m]
        return g
    return decorator


# sympy.interactive.session, with what `tokenize` and `untokenize` do to one
# line after the other
_TOKENS = re.compile(
    r"""(?P<space>[ \t\f]+)|(?P<newline>\n)"""
    r"""|(?P<number>0[xX][0-9a-fA-F_]+|0[bB][01_]+|0[oO][0-7_]+"""
    r"""|(?:[0-9][0-9_]*\.?[0-9_]*|\.[0-9][0-9_]*)(?:[eE][-+]?[0-9_]+)?[jJ]?)"""
    r"""|(?P<name>[A-Za-z_][A-Za-z_0-9]*)"""
    r"""|(?P<string>'[^'\n]*'|"[^"\n]*")"""
    r"""|(?P<op>\*\*=|//=|>>=|<<=|\.\.\.|\*\*|//|>>|<<|<=|>=|==|!=|->|:=|[-+*/%&|^@]=|[^\s\w])""")


def int_to_Integer(s):
    out, string, at = "", False, 0
    while at < len(s):
        found = _TOKENS.match(s, at)
        at = found.end()
        token = found.group()
        kind = [k for k in ("space", "newline", "number", "name", "string", "op") if found.group(k) is not None][0]
        if kind == "space":
            continue
        if kind == "string":
            out += " " + token if string else token
        elif kind == "number" and not ("." in token or "j" in token.lower() or "e" in token.lower()):
            out += "Integer (" + token + " )"
        elif kind in ("name", "number"):
            out += token + " "
        else:
            out += token
        string = kind == "string"
    return out


# sympy.combinatorics.tensor_can
riemann_bsgs = [0, 2], [Permutation(0, 1)(4, 5), Permutation(2, 3)(4, 5),
                        Permutation(5)(0, 2)(1, 3)]


# sympy.strategies.util
basic_fns = {"op": type,
             "new": Basic.__new__,
             "leaf": lambda x: not isinstance(x, Basic) or x.is_Atom,
             "children": lambda x: x.args}
expr_fns = {**basic_fns, "new": lambda op, *args: op(*args)}


class PicklableWithSlots:
    __slots__ = ()

    def __getstate__(self, cls=None):
        if cls is None:
            cls = self.__class__
        d = {}
        for c in cls.__bases__:
            if issubclass(c, PicklableWithSlots):
                d.update(c.__getstate__(self, c))
        for name in cls.__slots__:
            if hasattr(self, name):
                d[name] = getattr(self, name)
        return d

    def __setstate__(self, d):
        for name, value in d.items():
            setattr(self, name, value)


class ResolventException(Exception):
    pass


class Resolvent:
    def __init__(self, F, X, s):
        self.F = F
        self.X = X
        self.s = s

        self.m = len(s)
        self.t = None
        self.r = 0

        for monom, coeff in Poly(F).terms():
            if abs(coeff) != 1:
                raise ResolventException('Resolvent class expects forms with unit coeffs')
            t = sum(monom)
            if t != self.t and self.t is not None:
                raise ResolventException('Resolvent class expects homogeneous forms')
            self.t = t
            self.r += 1

        m, t, r = self.m, self.t, self.r
        if not m < r * 2**t:
            raise ResolventException('Resolvent class expects m < r*2^t')
        M = symbols('M')
        self.coeff_prec_func = Poly(r**m*(m*t + 1)*M**(m*t - 1))
        self.root_prec_func = Poly(r*(t + 1)*M**(t - 1))

        self.root_lambdas = [
            lambdify((~s[j])(X), F)
            for j in range(self.m)
        ]

        Y = symbols('Y')
        R = symbols(' '.join(f'R{i}' for i in range(m)))
        f = 1
        for r in R:
            f *= (Y - r)
        C = Poly(f, Y).coeffs()
        self.esf_lambdas = [lambdify(R, c) for c in C]


def _irref_of_numbers(a):
    # (ddm_irref for numbers of Python, where aij**-1 is a float)
    m = len(a)
    n = len(a[0])
    i = 0
    pivots = []
    for j in range(n):
        aij = a[i][j]
        if not aij:
            for ip in range(i+1, m):
                aij = a[ip][j]
                if aij:
                    a[i], a[ip] = a[ip], a[i]
                    break
            else:
                continue
        ai = a[i]
        aijinv = 1/aij
        for l in range(j, n):
            ai[l] *= aijinv
        for k, ak in enumerate(a):
            if k == i or not ak[j]:
                continue
            akj = ak[j]
            ak[j] -= akj
            for l in range(j+1, n):
                ak[l] -= akj * ai[l]
        pivots.append(j)
        i += 1
        if i >= m:
            break
    return pivots
# sympy.utilities.decorator
def deprecated(message, *, deprecated_since_version,
               active_deprecations_target, stacklevel=3):
    decorator_kwargs = {"deprecated_since_version": deprecated_since_version,
               "active_deprecations_target": active_deprecations_target}
    def deprecated_decorator(wrapped):
        if hasattr(wrapped, '__mro__'):  # wrapped is actually a class
            class wrapper(wrapped):
                __doc__ = wrapped.__doc__
                __module__ = wrapped.__module__
                _sympy_deprecated_func = wrapped
                if '__new__' in wrapped.__dict__:
                    def __new__(cls, *args, **kwargs):
                        sympy_deprecation_warning(message, **decorator_kwargs, stacklevel=stacklevel)
                        return super().__new__(cls, *args, **kwargs)
                else:
                    def __init__(self, *args, **kwargs):
                        sympy_deprecation_warning(message, **decorator_kwargs, stacklevel=stacklevel)
                        super().__init__(*args, **kwargs)
            wrapper.__name__ = wrapped.__name__
        else:
            @wraps(wrapped)
            def wrapper(*args, **kwargs):
                sympy_deprecation_warning(message, **decorator_kwargs, stacklevel=stacklevel)
                return wrapped(*args, **kwargs)
            wrapper._sympy_deprecated_func = wrapped
        return wrapper
    return deprecated_decorator


# sympy.utilities.decorator
class no_attrs_in_subclass:
    def __init__(self, cls, f):
        self.cls = cls
        self.f = f

    def __get__(self, instance, owner=None):
        if owner == self.cls:
            if hasattr(self.f, '__get__'):
                return self.f.__get__(instance, owner)
            return self.f
        raise AttributeError


# sympy.utilities.decorator
def public(obj):
    if hasattr(obj, "__globals__"):  # (a function)
        ns = obj.__globals__
        name = obj.__name__
    elif isinstance(obj, (type(type), type)):
        import sys
        ns = sys.modules[obj.__module__].__dict__
        name = obj.__name__
    else:
        raise TypeError("expected a function or a class, got %s" % obj)

    if "__all__" not in ns:
        ns["__all__"] = [name]
    else:
        ns["__all__"].append(name)

    return obj


# sympy.parsing.sympy_parser
class ParenthesisGroup(list):
    """List of tokens representing an expression in parentheses."""


# sympy.parsing.sympy_parser
class AppliedFunction:
    def __init__(self, function, args, exponent=None):
        if exponent is None:
            exponent = []
        self.function = function
        self.args = args
        self.exponent = exponent
        self.items = ['function', 'args', 'exponent']

    def expand(self):
        return [self.function, *self.args]

    def __getitem__(self, index):
        return getattr(self, self.items[index])

    def __repr__(self):
        return "AppliedFunction(%s, %s, %s)" % (self.function, self.args,
                                                self.exponent)


# The functions that `MonomialOps(n)` writes. (`n` is only the length.)
def MonomialOps__mul(self):
    return lambda A, B: tuple([a + b for a, b in zip(A, B)])


def MonomialOps__pow(self):
    return lambda A, k: tuple([a*k for a in A])


def MonomialOps__mulpow(self):
    return lambda A, B, k: tuple([a + b*k for a, b in zip(A, B)])


def MonomialOps__ldiv(self):
    return lambda A, B: tuple([a - b for a, b in zip(A, B)])


def MonomialOps__div(self):
    def monomial_div(A, B):
        C = tuple([a - b for a, b in zip(A, B)])
        return C if all(c >= 0 for c in C) else None
    return monomial_div


def MonomialOps__lcm(self):
    return lambda A, B: tuple([a if a >= b else b for a, b in zip(A, B)])


def MonomialOps__gcd(self):
    return lambda A, B: tuple([a if a <= b else b for a, b in zip(A, B)])


# sympy.core.cache
def _imported(module, name):
    names = {}
    exec(f"from {module} import {name}", names)
    return names[name]


def lazy_function(module : str, name : str):
    func = None

    def _get_function():
        nonlocal func
        if func is None:
            func = _imported(module, name)
        return func

    # The metaclass is needed so that help() shows the docstring
    class LazyFunctionMeta(type):
        @property
        def __doc__(self):
            docstring = _get_function().__doc__
            docstring += f"\n\nNote: this is a {self.__class__.__name__} wrapper of '{module}.{name}'"
            return docstring

    class LazyFunction(metaclass=LazyFunctionMeta):
        def __call__(self, *args, **kwargs):
            # inline get of function for performance gh-23832
            nonlocal func
            if func is None:
                func = _imported(module, name)
            return func(*args, **kwargs)

        @property
        def __doc__(self):
            docstring = _get_function().__doc__
            docstring += f"\n\nNote: this is a {self.__class__.__name__} wrapper of '{module}.{name}'"
            return docstring

        def __str__(self):
            return _get_function().__str__()

        def __repr__(self):
            return f"<{__class__.__name__} object at 0x{id(self):x}>: wrapping '{module}.{name}'"

    return LazyFunction()
