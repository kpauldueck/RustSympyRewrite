# Classes and functions of Python's standard library, as far as code around
# SymPy uses them. `library.rs` runs this file and takes the names from it.
import math
import re


class Fraction:
    def __init__(self, numerator=0, denominator=None):
        p, q = self._parts(numerator)
        if denominator is not None:
            if isinstance(numerator, (str, float)) or isinstance(denominator, (str, float)):
                raise TypeError("both arguments should be Rational instances")
            r, s = self._parts(denominator)
            p, q = p*s, q*r
        if q == 0:
            raise ZeroDivisionError("Fraction(%s, 0)" % p)
        g = math.gcd(p, q)
        if q < 0:
            g = -g
        self.numerator, self.denominator = p//g, q//g

    @staticmethod
    def _parts(x):
        if isinstance(x, int):
            return int(x), 1
        if isinstance(x, float) or isinstance(x, Decimal):
            return x.as_integer_ratio()
        if isinstance(x, str):
            text, slash, below = x.strip().partition("/")
            if slash:
                if not text.lstrip("+-").isdigit() or not below.isdigit():
                    raise ValueError("Invalid literal for Fraction: %r" % x)
                return int(text), int(below)
            try:
                return Decimal(text).as_integer_ratio()
            except ValueError:
                raise ValueError("Invalid literal for Fraction: %r" % x)
        if hasattr(x, "numerator") and hasattr(x, "denominator"):
            return int(x.numerator), int(x.denominator)
        raise TypeError("argument should be a string or a Rational instance")

    def as_integer_ratio(self):
        return self.numerator, self.denominator

    def limit_denominator(self, max_denominator=1000000):
        if max_denominator < 1:
            raise ValueError("max_denominator should be at least 1")
        if self.denominator <= max_denominator:
            return Fraction(self)
        p0, q0, p1, q1 = 0, 1, 1, 0
        n, d = self.numerator, self.denominator
        while True:
            a = n//d
            q2 = q0 + a*q1
            if q2 > max_denominator:
                break
            p0, q0, p1, q1 = p1, q1, p0 + a*p1, q2
            n, d = d, n - a*d
        k = (max_denominator - q0)//q1
        if 2*d*(q0 + k*q1) <= self.denominator:
            return Fraction(p1, q1)
        return Fraction(p0 + k*p1, q0 + k*q1)

    def __repr__(self):
        return "Fraction(%s, %s)" % (self.numerator, self.denominator)

    def __str__(self):
        if self.denominator == 1:
            return str(self.numerator)
        return "%s/%s" % (self.numerator, self.denominator)

    def __hash__(self):
        from sympy.external.gmpy import MPQ
        return hash(MPQ(self.numerator, self.denominator))

    def __bool__(self):
        return self.numerator != 0

    def __float__(self):
        return self.numerator/self.denominator

    def __int__(self):
        return -(-self.numerator//self.denominator) if self.numerator < 0 else self.numerator//self.denominator

    __trunc__ = __int__

    def __floor__(self):
        return self.numerator//self.denominator

    def __ceil__(self):
        return -(-self.numerator//self.denominator)

    def __neg__(self):
        return Fraction(-self.numerator, self.denominator)

    def __pos__(self):
        return Fraction(self.numerator, self.denominator)

    def __abs__(self):
        return Fraction(abs(self.numerator), self.denominator)

    def _with(self, other, op):
        if isinstance(other, float):
            return op(float(self), other)
        if isinstance(other, int):
            other = Fraction(other)
        if isinstance(other, Fraction):
            return op(self, other)
        return NotImplemented

    def __add__(self, other):
        if not isinstance(other, Fraction):
            return self._with(other, lambda a, b: a + b)
        a, b, c, d = self.numerator, self.denominator, other.numerator, other.denominator
        return Fraction(a*d + b*c, b*d)

    __radd__ = __add__

    def __sub__(self, other):
        if not isinstance(other, Fraction):
            return self._with(other, lambda a, b: a - b)
        return self + (-other)

    def __rsub__(self, other):
        return self._with(other, lambda a, b: b - a)

    def __mul__(self, other):
        if not isinstance(other, Fraction):
            return self._with(other, lambda a, b: a * b)
        return Fraction(self.numerator*other.numerator, self.denominator*other.denominator)

    __rmul__ = __mul__

    def __truediv__(self, other):
        if not isinstance(other, Fraction):
            return self._with(other, lambda a, b: a / b)
        return Fraction(self.numerator*other.denominator, self.denominator*other.numerator)

    def __rtruediv__(self, other):
        return self._with(other, lambda a, b: b / a)

    def __floordiv__(self, other):
        if not isinstance(other, Fraction):
            return self._with(other, lambda a, b: a // b)
        return (self/other).__floor__()

    def __mod__(self, other):
        if not isinstance(other, Fraction):
            return self._with(other, lambda a, b: a % b)
        return self - other*(self//other)

    def __pow__(self, other):
        if isinstance(other, Fraction) and other.denominator == 1:
            other = other.numerator
        if not isinstance(other, int):
            return float(self)**float(other)
        if other < 0:
            return Fraction(self.denominator**-other, self.numerator**-other)
        return Fraction(self.numerator**other, self.denominator**other)

    def _compared(self, other, op):
        if isinstance(other, float):
            return op(float(self), other)
        if hasattr(other, "numerator") and hasattr(other, "denominator"):
            return op(self.numerator*other.denominator, other.numerator*self.denominator)
        return NotImplemented

    def __eq__(self, other):
        return self._compared(other, lambda a, b: a == b)

    def __lt__(self, other):
        return self._compared(other, lambda a, b: a < b)

    def __le__(self, other):
        return self._compared(other, lambda a, b: a <= b)

    def __gt__(self, other):
        return self._compared(other, lambda a, b: a > b)

    def __ge__(self, other):
        return self._compared(other, lambda a, b: a >= b)


class Decimal:
    """`_value` is a Fraction, or 'inf', '-inf' or 'nan'."""

    def __init__(self, value="0"):
        self._digits, self._exp, self._sign = "0", 0, 0
        if isinstance(value, Decimal):
            self._digits, self._exp, self._sign = value._digits, value._exp, value._sign
        elif isinstance(value, float):
            if value != value or value in (float("inf"), -float("inf")):
                self._special(str(value))
                return
            p, q = value.as_integer_ratio()
            k = q.bit_length() - 1
            self._digits, self._exp, self._sign = str(abs(p)*5**k), -k, int(p < 0)
        elif isinstance(value, int):
            self._digits, self._sign = str(abs(value)), int(value < 0)
        elif isinstance(value, str):
            self._read(value.strip().replace("_", ""), value)
        else:
            raise TypeError("conversion to Decimal is not supported")

    def _special(self, text):
        sign = text[:1] == "-"
        name = text.lstrip("+-").lower()
        if name not in ("inf", "infinity", "nan"):
            return False
        self._digits, self._exp, self._sign = "", "n" if name == "nan" else "F", int(sign)
        return True

    def _read(self, text, value):
        if self._special(text):
            return
        body, e, exponent = text.lower().partition("e")
        self._sign = int(body[:1] == "-")
        if body[:1] in ("+", "-"):
            body = body[1:]
        whole, dot, part = body.partition(".")
        if not (whole + part).isdigit() or e and not exponent.lstrip("+-").isdigit():
            raise InvalidOperation([ConversionSyntax])
        self._digits = (whole + part).lstrip("0") or "0"
        self._exp = (int(exponent) if e else 0) - len(part)

    def is_finite(self):
        return isinstance(self._exp, int)

    def is_nan(self):
        return self._exp == "n"

    def is_infinite(self):
        return self._exp == "F"

    def is_signed(self):
        return self._sign == 1

    def is_zero(self):
        return self._digits == "0"

    def as_tuple(self):
        digits = tuple([int(d) for d in self._digits])
        return self._sign, digits if self.is_finite() else (0,)*self.is_infinite(), self._exp

    def as_integer_ratio(self):
        if self.is_nan():
            raise ValueError("cannot convert NaN to integer ratio")
        if self.is_infinite():
            raise OverflowError("cannot convert Infinity to integer ratio")
        n = int(self._digits)*(-1)**self._sign
        f = Fraction(n*10**self._exp) if self._exp >= 0 else Fraction(n, 10**-self._exp)
        return f.numerator, f.denominator

    def __str__(self):
        sign = "-" if self._sign else ""
        if not self.is_finite():
            return sign + ("NaN" if self.is_nan() else "Infinity")
        left = self._exp + len(self._digits)
        dot = left if self._exp <= 0 and left > -6 else 1
        if dot <= 0:
            text = "0." + "0"*-dot + self._digits
        elif dot >= len(self._digits):
            text = self._digits + "0"*(dot - len(self._digits))
        else:
            text = self._digits[:dot] + "." + self._digits[dot:]
        return sign + text + ("" if left == dot else "E%+d" % (left - dot))

    def __repr__(self):
        return "Decimal('%s')" % str(self)

    def __float__(self):
        return float(str(self))

    def __int__(self):
        return int(Fraction(self))

    def __bool__(self):
        return not self.is_zero()

    def __hash__(self):
        return hash(Fraction(self)) if self.is_finite() else hash(float(self))

    def _compared(self, other, op):
        if isinstance(other, (int, float)):
            other = Decimal(other)
        if not isinstance(other, Decimal):
            return NotImplemented
        if self.is_finite() and other.is_finite():
            return op(Fraction(self), Fraction(other))
        finite = lambda x: 0.0 if x.is_finite() else float(x)
        return op(finite(self), finite(other))

    def __eq__(self, other):
        return self._compared(other, lambda a, b: a == b)

    def __lt__(self, other):
        return self._compared(other, lambda a, b: a < b)

    def __le__(self, other):
        return self._compared(other, lambda a, b: a <= b)

    def __gt__(self, other):
        return self._compared(other, lambda a, b: a > b)

    def __ge__(self, other):
        return self._compared(other, lambda a, b: a >= b)

    def __neg__(self):
        x = Decimal(self)
        x._sign = 1 - x._sign
        return x

    def __abs__(self):
        x = Decimal(self)
        x._sign = 0
        return x


class DecimalException(ArithmeticError):
    pass


class InvalidOperation(DecimalException):
    pass


class ConversionSyntax(InvalidOperation):
    pass


def itemgetter(item, *items):
    if items:
        return lambda o: tuple([o[i] for i in (item,) + items])
    return lambda o: o[item]


def attrgetter(attr, *attrs):
    def get(o, name):
        for part in name.split("."):
            o = getattr(o, part)
        return o
    if attrs:
        return lambda o: tuple([get(o, a) for a in (attr,) + attrs])
    return lambda o: get(o, attr)


def methodcaller(name, *args, **kwargs):
    return lambda o: getattr(o, name)(*args, **kwargs)


def wrap(text, width=70, initial_indent="", subsequent_indent=""):
    lines, line = [], ""
    for word in text.split():
        indent = subsequent_indent if lines else initial_indent
        while True:
            room = width - len(indent)
            if line and len(line) + 1 + len(word) <= room:
                line = line + " " + word
                break
            if line:
                lines.append(indent + line)
                line, indent = "", subsequent_indent
                continue
            if len(word) <= room:
                line = word
                break
            if "-" in word:
                raise NotImplementedError("textwrap: a long word with a hyphen")
            lines.append(indent + word[:room])
            word, indent = word[room:], subsequent_indent
    if line:
        lines.append((subsequent_indent if lines else initial_indent) + line)
    return lines


def fill(text, width=70, initial_indent="", subsequent_indent=""):
    return "\n".join(wrap(text, width, initial_indent, subsequent_indent))


def indent(text, prefix, predicate=None):
    keep = predicate or (lambda line: line.strip())
    return "".join([prefix + line if keep(line) else line for line in text.splitlines(True)])


class ChainMap(dict):
    def __init__(self, *maps):
        self.maps = list(maps) or [{}]
        for m in reversed(self.maps):
            self.update(m)

    def __repr__(self):
        return "ChainMap(%s)" % ", ".join([repr(m) for m in self.maps])


# What `collections.abc.MutableSet` gives to a class with `__contains__`,
# `__iter__`, `__len__`, `add` and `discard`.
class MappingMethods:
    __marker = object()

    def __contains__(self, key):
        try:
            self[key]
        except KeyError:
            return False
        else:
            return True

    def __eq__(self, other):
        if not isinstance(other, (dict, MappingMethods)):
            return NotImplemented
        return dict(self.items()) == dict(other.items())

    def get(self, key, default=None):
        try:
            return self[key]
        except KeyError:
            return default

    def keys(self):
        return {key: None for key in self}.keys()

    def items(self):
        return {key: self[key] for key in self}.items()

    def values(self):
        return {key: self[key] for key in self}.values()

    def pop(self, key, default=__marker):
        try:
            value = self[key]
        except KeyError:
            if default is self.__marker:
                raise
            return default
        else:
            del self[key]
            return value

    def popitem(self):
        try:
            key = next(iter(self))
        except StopIteration:
            raise KeyError from None
        value = self[key]
        del self[key]
        return key, value

    def clear(self):
        try:
            while True:
                self.popitem()
        except KeyError:
            pass

    def update(self, other=(), /, **kwds):
        if hasattr(other, "keys"):
            for key in other.keys():
                self[key] = other[key]
        else:
            for key, value in other:
                self[key] = value
        for key, value in kwds.items():
            self[key] = value

    def setdefault(self, key, default=None):
        try:
            return self[key]
        except KeyError:
            self[key] = default
        return default


class SetMethods:
    @classmethod
    def _from_iterable(cls, it):
        return cls(it)

    def __str__(self):
        return self.__repr__()

    def __le__(self, other):
        if not _set_like(other):
            return NotImplemented
        return len(self) <= len(other) and all(x in other for x in self)

    def __lt__(self, other):
        if not _set_like(other):
            return NotImplemented
        return len(self) < len(other) and self.__le__(other)

    def __ge__(self, other):
        if not _set_like(other):
            return NotImplemented
        return len(self) >= len(other) and all(x in self for x in other)

    def __gt__(self, other):
        if not _set_like(other):
            return NotImplemented
        return len(self) > len(other) and self.__ge__(other)

    def __eq__(self, other):
        if not _set_like(other):
            return NotImplemented
        return len(self) == len(other) and self.__le__(other)

    __hash__ = None

    def __and__(self, other):
        if not hasattr(other, "__iter__"):
            return NotImplemented
        return self._from_iterable([x for x in other if x in self])

    __rand__ = __and__

    def isdisjoint(self, other):
        return not any(x in self for x in other)

    def __or__(self, other):
        if not hasattr(other, "__iter__"):
            return NotImplemented
        return self._from_iterable([x for s in (self, other) for x in s])

    __ror__ = __or__

    def __sub__(self, other):
        if not hasattr(other, "__iter__"):
            return NotImplemented
        if not _set_like(other):
            other = self._from_iterable(other)
        return self._from_iterable([x for x in self if x not in other])

    def __rsub__(self, other):
        if not hasattr(other, "__iter__"):
            return NotImplemented
        if not _set_like(other):
            other = self._from_iterable(other)
        return self._from_iterable([x for x in other if x not in self])

    def __xor__(self, other):
        if not hasattr(other, "__iter__"):
            return NotImplemented
        if not _set_like(other):
            other = self._from_iterable(other)
        return (self - other) | (other - self)

    __rxor__ = __xor__

    def remove(self, value):
        if value not in self:
            raise KeyError(value)
        self.discard(value)

    def clear(self):
        try:
            while True:
                self.pop()
        except KeyError:
            pass

    def __ior__(self, it):
        for x in it:
            self.add(x)
        return self

    def __iand__(self, it):
        for x in self - it:
            self.discard(x)
        return self

    def __isub__(self, it):
        if it is self:
            self.clear()
        else:
            for x in it:
                self.discard(x)
        return self


def _set_like(o):
    return isinstance(o, (set, frozenset, SetMethods))


class Random:
    def __init__(self, x=None):
        import random
        self._at = random._new(x)

    def _call(self, name, *args):
        import random
        return random._own(self._at, name, *args)

    def seed(self, a=None):
        import random
        self._at = random._new(a)

    def random(self):
        return self._call("random")

    def uniform(self, a, b):
        return self._call("uniform", a, b)

    def choice(self, seq):
        return self._call("choice", seq)

    def shuffle(self, x):
        return self._call("shuffle", x)

    def sample(self, population, k):
        return self._call("sample", population, k)

    def randint(self, a, b):
        return self._call("randint", a, b)

    def randrange(self, start, *stop):
        return self._call("randrange", start, *stop)


class BytesIO:
    def __init__(self, initial_bytes=b""):
        self._parts, self._at, self.closed = initial_bytes, 0, False

    def write(self, b):
        self._parts = self._parts[:self._at] + b + self._parts[self._at + len(b):]
        self._at += len(b)
        return len(b)

    def getvalue(self):
        return self._parts

    def read(self, size=-1):
        start, end = self._at, len(self._parts) if size is None or size < 0 else self._at + size
        out = self._parts[start:end]
        self._at += len(out)
        return out

    def seek(self, pos):
        self._at = pos
        return pos

    def tell(self):
        return self._at

    def close(self):
        self.closed = True

    def __enter__(self):
        return self

    def __exit__(self, *args):
        self.close()


def _enum__repr__(self):
    return '<%s.%s: %r>' % (self.__class__.__name__, self.name, self.value)


def _enum__str__(self):
    return '%s.%s' % (self.__class__.__name__, self.name)


# bisect
def bisect_right(a, x, lo=0, hi=None, *, key=None):
    if lo < 0:
        raise ValueError("lo must be non-negative")
    if hi is None:
        hi = len(a)
    while lo < hi:
        mid = (lo + hi) // 2
        if x < (a[mid] if key is None else key(a[mid])):
            hi = mid
        else:
            lo = mid + 1
    return lo


def bisect_left(a, x, lo=0, hi=None, *, key=None):
    if lo < 0:
        raise ValueError("lo must be non-negative")
    if hi is None:
        hi = len(a)
    while lo < hi:
        mid = (lo + hi) // 2
        if (a[mid] if key is None else key(a[mid])) < x:
            lo = mid + 1
        else:
            hi = mid
    return lo


def insort_right(a, x, lo=0, hi=None, *, key=None):
    a.insert(bisect_right(a, x if key is None else key(x), lo, hi, key=key), x)


def insort_left(a, x, lo=0, hi=None, *, key=None):
    a.insert(bisect_left(a, x if key is None else key(x), lo, hi, key=key), x)


# pytest, for numbers and sequences of them
class approx:
    def __init__(self, expected):
        self.expected = expected

    def _near(self, a, b):
        return a == b or abs(a - b) <= max(1e-6*abs(b), 1e-12)

    def __eq__(self, actual):
        if isinstance(self.expected, (list, tuple)) or hasattr(self.expected, "__len__"):
            return len(actual) == len(self.expected) and all(
                [self._near(a, b) for a, b in zip(actual, self.expected)])
        return self._near(actual, self.expected)


def importorskip(modname, minversion=None, reason=None):
    from sympy.testing.pytest import Skipped
    from sympy.external import import_module
    module = import_module(modname)
    if module is None:
        raise Skipped("could not import %r" % modname)
    return module


# fnmatch
def translate(pat):
    out, i, n = [], 0, len(pat)
    while i < n:
        c = pat[i]
        i += 1
        if c == "*":
            if out[-1:] != [".*"]:
                out.append(".*")
        elif c == "?":
            out.append(".")
        elif c == "[" and "]" in pat[i + 1:]:
            end = pat.index("]", i + 1)
            chosen = pat[i:end].replace("\\", "\\\\")
            i = end + 1
            out.append("[%s]" % ("^" + chosen[1:] if chosen[0] == "!" else chosen))
        else:
            out.append(re.escape(c))
    return r"(?s:%s)\Z" % "".join(out)


def fnmatchcase(name, pat):
    return re.match(translate(pat), name) is not None


def fnmatch(name, pat):
    return fnmatchcase(name, pat)


# `mpmath.libmp.to_rational`.
def to_rational(s):
    sign, man, exp, bc = s
    if sign:
        man = -man
    if bc == -1:
        raise ValueError("required a finite number")
    if exp >= 0:
        return man * (1 << exp), 1
    return man, 1 << (-exp)


# `threading.local`, for the only thread.
class _local:
    pass


# `functools.singledispatch`.
class singledispatch:
    def __init__(self, func):
        self.func = func
        self.registry = []
        self.__name__ = func.__name__

    def register(self, cls, func=None):
        if func is None:
            return lambda f: self.register(cls, f)
        self.registry.insert(0, (cls, func))
        return func

    def dispatch(self, cls):
        found = [(c, f) for c, f in self.registry if issubclass(cls, c)]
        for c, f in found:
            if all(issubclass(c, d) for d, _ in found):
                return f
        return self.func

    def __call__(self, *args, **kwargs):
        for c, f in self.registry:
            if isinstance(args[0], c):
                return self.dispatch(type(args[0]))(*args, **kwargs)
        return self.func(*args, **kwargs)
