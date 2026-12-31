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

    # (the default context: 28 digits, half to even)
    @staticmethod
    def _rounded(n, exp, more=False):
        sign, digits = int(n < 0), str(abs(n))
        extra = len(digits) - 28
        if extra > 0:
            whole, rest = int(digits[:28]), int(digits[28:])
            half = 5*10**(extra - 1)
            if rest > half or rest == half and (more or whole % 2):
                whole += 1
            digits, exp = str(whole), exp + extra
            if len(digits) > 28:
                digits, exp = digits[:28], exp + 1
        x = Decimal(0)
        x._digits, x._exp, x._sign = digits, exp, sign
        return x

    def _int(self):
        return -int(self._digits) if self._sign else int(self._digits)

    def _other(self, other):
        if isinstance(other, int):
            other = Decimal(other)
        return other if isinstance(other, Decimal) else None

    def _with_special(self, other, op):
        def small(x):
            if x.is_finite():
                return 0.0 if x.is_zero() else -1.0 if x._sign else 1.0
            return float(x)
        a, b = small(self), small(other)
        r = op(a, b)
        if r != r and a == a and b == b:
            raise InvalidOperation([InvalidOperation])
        return Decimal("NaN" if r != r else "Infinity" if r > 0 else "-Infinity")

    def __add__(self, other):
        other = self._other(other)
        if other is None:
            return NotImplemented
        if not (self.is_finite() and other.is_finite()):
            return self._with_special(other, lambda a, b: a + b)
        exp = min(self._exp, other._exp)
        n = self._int()*10**(self._exp - exp) + other._int()*10**(other._exp - exp)
        return self._rounded(n, exp)

    __radd__ = __add__

    def __sub__(self, other):
        other = self._other(other)
        return NotImplemented if other is None else self + (-other)

    def __rsub__(self, other):
        other = self._other(other)
        return NotImplemented if other is None else other + (-self)

    def __mul__(self, other):
        other = self._other(other)
        if other is None:
            return NotImplemented
        if not (self.is_finite() and other.is_finite()):
            return self._with_special(other, lambda a, b: a*b)
        x = self._rounded(self._int()*other._int(), self._exp + other._exp)
        x._sign = self._sign ^ other._sign
        return x

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = self._other(other)
        if other is None:
            return NotImplemented
        if other.is_infinite() and self.is_finite():
            x = Decimal("0E-1000026")
            x._sign = self._sign ^ other._sign
            return x
        if not (self.is_finite() and other.is_finite()):
            sign = -1.0 if other._sign else 1.0
            return self._with_special(other, lambda a, b: a*(b or sign) if b == b and abs(b) < 2 else a/b)
        if other.is_zero():
            if self.is_zero():
                raise InvalidOperation([DivisionUndefined])
            raise DivisionByZero([DivisionByZero])
        best = self._exp - other._exp
        shift = max(0, len(other._digits) - len(self._digits) + 29)
        n, rest = divmod(int(self._digits)*10**shift, int(other._digits))
        exp = best - shift
        if not rest:
            while exp < best and n % 10 == 0:
                n, exp = n//10, exp + 1
        x = self._rounded(n, exp, bool(rest))
        x._sign = self._sign ^ other._sign
        return x

    def __rtruediv__(self, other):
        other = self._other(other)
        return NotImplemented if other is None else other/self


class DecimalException(ArithmeticError):
    pass


class InvalidOperation(DecimalException):
    pass


class ConversionSyntax(InvalidOperation):
    pass


class DivisionByZero(DecimalException, ZeroDivisionError):
    pass


class DivisionUndefined(InvalidOperation, ZeroDivisionError):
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

    def getrandbits(self, k):
        return self._call("getrandbits", k)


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


# heapq (the order in the list is that of Python's: a hole goes down to the
# end first, and what fills it comes up from there)
def _up(heap, i, x):
    while i > 0:
        above = (i - 1) // 2
        if not x < heap[above]:
            break
        heap[i] = heap[above]
        i = above
    heap[i] = x


def _down(heap, start):
    x, i, n = heap[start], start, len(heap)
    child = 2*i + 1
    while child < n:
        if child + 1 < n and not heap[child] < heap[child + 1]:
            child += 1
        heap[i] = heap[child]
        i, child = child, 2*child + 1
    while i > start:
        above = (i - 1) // 2
        if not x < heap[above]:
            break
        heap[i] = heap[above]
        i = above
    heap[i] = x


def heappush(heap, item):
    heap.append(item)
    _up(heap, len(heap) - 1, item)


def heappop(heap):
    if not heap:
        raise IndexError("index out of range")
    last = heap.pop()
    if not heap:
        return last
    first, heap[0] = heap[0], last
    _down(heap, 0)
    return first


def heapreplace(heap, item):
    if not heap:
        raise IndexError("index out of range")
    first, heap[0] = heap[0], item
    _down(heap, 0)
    return first


def heappushpop(heap, item):
    if heap and heap[0] < item:
        item, heap[0] = heap[0], item
        _down(heap, 0)
    return item


def heapify(x):
    for i in reversed(range(len(x) // 2)):
        _down(x, i)


def nsmallest(n, iterable, key=None):
    return sorted(iterable, key=key)[:max(n, 0)]


def nlargest(n, iterable, key=None):
    return sorted(iterable, key=key, reverse=True)[:max(n, 0)]


def merge(*iterables, key=None, reverse=False):
    first = []
    for it in map(iter, iterables):
        for x in it:
            first.append((x if key is None else key(x), x, it))
            break
    while first:
        i = 0
        for j in range(1, len(first)):
            if (first[i][0] < first[j][0]) if reverse else (first[j][0] < first[i][0]):
                i = j
        yield first[i][1]
        it = first[i][2]
        for x in it:
            first[i] = (x if key is None else key(x), x, it)
            break
        else:
            del first[i]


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


class _Raises:
    def __init__(self, expected, match):
        self.expected, self.match = expected, match

    def __enter__(self):
        from sympy.testing.pytest import ExceptionInfo
        self.info = ExceptionInfo(None)
        return self.info

    def __exit__(self, kind, value, traceback):
        import re
        from sympy.testing.pytest import Failed
        if kind is None:
            raise Failed("DID NOT RAISE %r" % (self.expected,))
        if not issubclass(kind, self.expected):
            return False
        self.info.value, self.info.type = value, kind
        if self.match is not None and not re.search(self.match, str(value)):
            raise AssertionError("Regex pattern did not match.\n  Expected regex: %r\n  Actual message: %r"
                                 % (self.match, str(value)))
        return True


def raises(expected_exception, *args, match=None, **kwargs):
    context = _Raises(expected_exception, match)
    if not args:
        if kwargs:
            raise TypeError("Unexpected keyword arguments passed to pytest.raises: "
                            + ", ".join(sorted(kwargs)))
        return context
    if not callable(args[0]):
        raise TypeError("%r object (type: %s) must be callable" % (args[0], type(args[0])))
    with context as info:
        args[0](*args[1:], **kwargs)
    return info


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


def iskeyword(s):
    return s in {
        "False", "None", "True", "and", "as", "assert", "async", "await", "break", "class", "continue",
        "def", "del", "elif", "else", "except", "finally", "for", "from", "global", "if", "import",
        "in", "is", "lambda", "nonlocal", "not", "or", "pass", "raise", "return", "try", "while",
        "with", "yield"}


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


# enum
class auto:
    pass


# dataclasses
class _Missing:
    def __repr__(self):
        return "<dataclasses._MISSING_TYPE object>"


_MISSING = _Missing()


class FrozenInstanceError(AttributeError):
    pass


class Field:
    def __init__(self, default, default_factory, init, repr, compare, kw_only):
        self.name = None
        self.type = None
        self.default = default
        self.default_factory = default_factory
        self.init = init
        self.repr = repr
        self.compare = compare
        self.kw_only = kw_only


def field(*, default=_MISSING, default_factory=_MISSING, init=True, repr=True, compare=True, kw_only=False):
    if default is not _MISSING and default_factory is not _MISSING:
        raise ValueError("cannot specify both default and default_factory")
    return Field(default, default_factory, init, repr, compare, kw_only)


def _dataclass_init(cls, all_fields, frozen):
    taken = [f for f in all_fields if f.init]
    by_place = [f for f in taken if not f.kw_only]
    given_default = False
    for f in by_place:
        if f.default is not _MISSING or f.default_factory is not _MISSING:
            given_default = True
        elif given_default:
            raise TypeError("non-default argument %r follows default argument" % f.name)

    names = [f.name for f in taken]
    plain = len(by_place) == len(all_fields)

    def __init__(self, *args, **kwds):
        if plain and not kwds and len(args) == len(names):
            for name, v in zip(names, args):
                object.__setattr__(self, name, v)
            if hasattr(self, "__post_init__"):
                self.__post_init__()
            return
        start = cls.__name__ + ".__init__()"
        if len(args) > len(by_place):
            least = [f for f in by_place if f.default is _MISSING and f.default_factory is _MISSING]
            many = len(by_place) + 1
            count = str(many) if len(least) == len(by_place) else "from %d to %d" % (len(least) + 1, many)
            raise TypeError("%s takes %s positional argument%s but %d were given" % (
                start, count, "" if many == 1 else "s", len(args) + 1))
        values = {}
        for f, v in zip(by_place, args):
            values[f.name] = v
        for k in kwds:
            if k in values:
                raise TypeError("%s got multiple values for argument %r" % (start, k))
            if k not in names:
                raise TypeError("%s got an unexpected keyword argument %r" % (start, k))
            values[k] = kwds[k]
        missing = [f.name for f in taken if f.name not in values and f.default is _MISSING and f.default_factory is _MISSING]
        if missing:
            shown = [repr(n) for n in missing]
            text = shown[0] if len(shown) == 1 else ", ".join(shown[:-1]) + ("," if len(shown) > 2 else "") + " and " + shown[-1]
            raise TypeError("%s missing %d required positional argument%s: %s" % (start, len(shown), "s"*(len(shown) > 1), text))
        for f in all_fields:
            if f.name in values:
                v = values[f.name]
            elif f.default is not _MISSING:
                v = f.default
            elif f.default_factory is not _MISSING:
                v = f.default_factory()
            else:
                continue
            object.__setattr__(self, f.name, v)
        if hasattr(self, "__post_init__"):
            self.__post_init__()
    return __init__


def _dataclass_made(cls, init, repr_, eq, order, frozen, kw_only):
    found = {}
    for base in cls.__mro__[1:]:
        if getattr(base, "_dataclass_frozen", frozen) != frozen:
            raise TypeError("cannot inherit frozen dataclass from a non-frozen one" if frozen
                            else "cannot inherit non-frozen dataclass from a frozen one")
    cls._dataclass_frozen = frozen
    for base in reversed(cls.__mro__[1:]):
        for f in getattr(base, "__dataclass_fields__", {}).values():
            found[f.name] = f
    mine = cls.__dict__
    own = mine["__annotations__"] if "__annotations__" in mine else {}
    for name in own:
        default = mine[name] if name in mine else _MISSING
        if isinstance(default, Field):
            f = default
            if f.default is _MISSING:
                delattr(cls, name)
            else:
                setattr(cls, name, f.default)
        else:
            if isinstance(default, (list, dict, set)):
                raise ValueError("mutable default %s for field %s is not allowed: use default_factory" % (type(default), name))
            f = field(default=default)
        f.name, f.type = name, own[name]
        f.kw_only = f.kw_only or kw_only
        found[name] = f
    cls.__dataclass_fields__ = found
    if "__match_args__" not in cls.__dict__:
        cls.__match_args__ = tuple([f.name for f in found.values() if f.init and not f.kw_only])
    all_fields = list(found.values())
    compared = [f.name for f in all_fields if f.compare]

    def key(o):
        return tuple([getattr(o, n) for n in compared])

    def __repr__(self):
        shown = ["%s=%r" % (f.name, getattr(self, f.name)) for f in all_fields if f.repr]
        return self.__class__.__qualname__ + "(" + ", ".join(shown) + ")"

    def __eq__(self, other):
        if other.__class__ is not self.__class__:
            return NotImplemented
        return key(self) == key(other)

    def __lt__(self, other):
        return key(self) < key(other) if other.__class__ is self.__class__ else NotImplemented

    def __le__(self, other):
        return key(self) <= key(other) if other.__class__ is self.__class__ else NotImplemented

    def __gt__(self, other):
        return key(self) > key(other) if other.__class__ is self.__class__ else NotImplemented

    def __ge__(self, other):
        return key(self) >= key(other) if other.__class__ is self.__class__ else NotImplemented

    def __hash__(self):
        return hash(key(self))

    def __setattr__(self, name, value):
        raise FrozenInstanceError("cannot assign to field %r" % name)

    if init:
        cls.__init__ = _dataclass_init(cls, all_fields, frozen)
    if repr_ and "__repr__" not in cls.__dict__:
        cls.__repr__ = __repr__
    own_hash = "__hash__" in cls.__dict__ and cls.__dict__["__hash__"] is not None
    if eq and "__eq__" not in cls.__dict__:
        cls.__eq__ = __eq__
    if order:
        cls.__lt__, cls.__le__, cls.__gt__, cls.__ge__ = __lt__, __le__, __gt__, __ge__
    if eq and not own_hash:
        cls.__hash__ = __hash__ if frozen else None
    if frozen:
        cls.__setattr__ = __setattr__
    return cls


def dataclass(cls=None, *, init=True, repr=True, eq=True, order=False, frozen=False, kw_only=False, slots=False):
    def made(c):
        return _dataclass_made(c, init, repr, eq, order, frozen, kw_only)
    return made if cls is None else made(cls)


def fields(o):
    if not hasattr(o, "__dataclass_fields__"):
        raise TypeError("must be called with a dataclass type or instance")
    return tuple(o.__dataclass_fields__.values())


def is_dataclass(o):
    return hasattr(o, "__dataclass_fields__")


def _plain(o, whole):
    if is_dataclass(o) and not isinstance(o, type):
        return whole([(f.name, _plain(getattr(o, f.name), whole)) for f in fields(o)])
    if type(o) in (list, tuple):
        return type(o)([_plain(x, whole) for x in o])
    if type(o) is dict:
        return {_plain(k, whole): _plain(v, whole) for k, v in o.items()}
    return o


def asdict(o):
    if not is_dataclass(o) or isinstance(o, type):
        raise TypeError("asdict() should be called on dataclass instances")
    return _plain(o, dict)


def astuple(o):
    if not is_dataclass(o) or isinstance(o, type):
        raise TypeError("astuple() should be called on dataclass instances")
    return _plain(o, lambda pairs: tuple([v for _, v in pairs]))


def replace(o, **changes):
    if not is_dataclass(o) or isinstance(o, type):
        raise TypeError("replace() should be called on dataclass instances")
    for f in fields(o):
        if f.init and f.name not in changes:
            changes[f.name] = getattr(o, f.name)
    return o.__class__(**changes)


# types
class SimpleNamespace:
    def __init__(self, **kwds):
        for k in kwds:
            setattr(self, k, kwds[k])

    def __repr__(self):
        return "namespace(" + ", ".join(["%s=%r" % (k, v) for k, v in self.__dict__.items()]) + ")"

    def __eq__(self, other):
        return self.__dict__ == other.__dict__ if isinstance(other, SimpleNamespace) else NotImplemented


class cached_property:
    def __init__(self, func):
        self.func = func
        self.attrname = None
        self.__doc__ = func.__doc__

    def __set_name__(self, owner, name):
        self.attrname = name

    def __get__(self, instance, owner=None):
        if instance is None:
            return self
        if self.attrname is None:
            raise TypeError("Cannot use cached_property instance without calling __set_name__ on it.")
        value = self.func(instance)
        instance.__dict__[self.attrname] = value
        return value


def total_ordering(cls):
    own = [n for n in ("__lt__", "__le__", "__gt__", "__ge__") if any(n in _own_names(c) for c in cls.__mro__)]
    if not own:
        raise ValueError("must define at least one ordering operation: < > <= >=")
    root = own[0]
    less, strict = root in ("__lt__", "__le__"), root in ("__lt__", "__gt__")

    def base(a, b):
        return getattr(a, root)(b)

    # (`a < b` from `a <= b` and `a != b`, and so on)
    def opposite(a, b):
        r = base(a, b)
        if r is NotImplemented:
            return r
        return (not r and a != b) if strict else (not r or a == b)

    def other_kind(a, b):
        r = base(a, b)
        if r is NotImplemented:
            return r
        return (r or a == b) if strict else (r and a != b)

    def negated(a, b):
        r = base(a, b)
        return r if r is NotImplemented else not r

    names = {
        (True, True): "__lt__", (True, False): "__le__",
        (False, True): "__gt__", (False, False): "__ge__",
    }
    made = {
        names[not less, strict]: opposite,
        names[less, not strict]: other_kind,
        names[not less, not strict]: negated,
    }
    for name, f in made.items():
        if name not in own:
            setattr(cls, name, f)
    return cls


def _own_names(c):
    return () if c is object else c.__dict__


class Template:
    delimiter = "$"

    def __init__(self, template):
        self.template = template

    def _replace(self, mapping, kws, safe):
        values = {**mapping, **kws}

        def convert(m):
            if m.group(1) is not None:
                return "$"
            name = m.group(2) or m.group(3)
            if name is None:
                if safe:
                    return m.group(0)
                raise ValueError("Invalid placeholder in string")
            if safe and name not in values:
                return m.group(0)
            return str(values[name])
        return re.sub(r"\$(?:(\$)|([_a-zA-Z][_a-zA-Z0-9]*)|\{([_a-zA-Z][_a-zA-Z0-9]*)\}|)", convert, self.template)

    def substitute(self, mapping={}, /, **kws):
        return self._replace(mapping, kws, False)

    def safe_substitute(self, mapping={}, /, **kws):
        return self._replace(mapping, kws, True)

class TemporaryDirectory:
    def __init__(self, suffix=None, prefix=None, dir=None, ignore_cleanup_errors=False, *, delete=True):
        from tempfile import mkdtemp
        self.name = mkdtemp(suffix, prefix, dir)
        self._delete = delete

    def __repr__(self):
        return '<TemporaryDirectory %r>' % (self.name,)

    def __enter__(self):
        return self.name

    def __exit__(self, exc, value, tb):
        if self._delete:
            self.cleanup()

    def cleanup(self):
        import os
        import shutil
        if os.path.exists(self.name):
            shutil.rmtree(self.name)

class NamedTemporaryFile:
    # (it is written at once; nothing here reads from it)
    def __init__(self, mode='w+b', suffix=None, prefix=None, dir=None, delete=True):
        from tempfile import _new_file
        self.name = _new_file(suffix, prefix, dir)
        self.delete = delete
        self.mode = mode

    def write(self, data):
        from tempfile import _append
        if 'b' not in self.mode:
            _append(self.name, data.encode('utf-8'))
        elif not isinstance(data, bytes):
            raise TypeError("a bytes-like object is required, not '%s'" % type(data).__name__)
        else:
            _append(self.name, data)
        return len(data)

    def flush(self):
        pass

    def __getattr__(self, name):
        from tempfile import _file_method
        return _file_method(name)

    def close(self):
        import os
        if self.delete and os.path.exists(self.name):
            os.remove(self.name)

    def __enter__(self):
        return self

    def __exit__(self, exc, value, tb):
        self.close()

class Token(str):
    # lark.lexer.Token (without its place in the text)
    def __new__(cls, type, value):
        self = str.__new__(cls, value)
        self.type = type
        self.value = value
        return self

    def __repr__(self):
        return 'Token(%r, %r)' % (self.type, self.value)

    def __eq__(self, other):
        if isinstance(other, Token) and self.type != other.type:
            return False
        return self.value == str(other) if isinstance(other, str) else False

    __hash__ = str.__hash__

# os.walk
def walk(top, topdown=True, onerror=None, followlinks=False):
    import os
    dirs, files = [], []
    for name in os.listdir(top):
        (dirs if os.path.isdir(os.path.join(top, name)) else files).append(name)
    if topdown:
        yield top, dirs, files
    for name in dirs:
        yield from walk(os.path.join(top, name), topdown, onerror, followlinks)
    if not topdown:
        yield top, dirs, files
