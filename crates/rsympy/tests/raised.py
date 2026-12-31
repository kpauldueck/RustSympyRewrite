from sympy import *
from sympy.simplify.sqrtdenest import _sqrtdenest_rec, SqrtdenestStopIteration
from sympy.simplify.radsimp import _split_gcd
out = []
class Own(ValueError):
    pass
class M:
    def __init__(self, keep): self.keep = keep
    def __enter__(self): return self
    def __exit__(self, a, b, c):
        out.append(('exit', a and a.__name__))
        return self.keep
def loops(n):
    for i in range(n):
        while True:
            try:
                if i == 1: raise KeyError(i)
                if i == 2: raise Own('two', i)
                if i == 3: raise IndexError
                break
            except KeyError as e:
                out.append(repr(e)); break
            except (Own, IndexError) as e:
                out.append(repr(e)); break
            finally:
                out.append(i)
        else:
            out.append('never')
    return 'end'
def swallow():
    try:
        raise ValueError('gone')
    finally:
        return 'kept'
def again():
    try:
        try:
            raise ValueError('a')
        except ValueError as e:
            raise TypeError('b') from e
        finally:
            out.append('f')
    except TypeError as e:
        return str(e), repr(e.__cause__)
def bare():
    try:
        try:
            raise Own('x')
        except ValueError:
            raise
    except Own as e:
        return type(e).__name__, e.args
def orelse():
    try:
        try:
            pass
        except ValueError:
            out.append('no')
        else:
            raise ValueError('else')
    except ValueError as e:
        return str(e)
def managed(keep):
    try:
        with M(keep):
            raise ValueError('w')
        return 'on'
    except ValueError as e:
        return 'out ' + str(e)
def switched():
    try:
        with evaluate(False):
            raise ValueError('q')
    except ValueError:
        return Add(1, 1)
def gen():
    for i in range(3):
        try:
            yield i
            if i == 1: raise ValueError(i)
        except ValueError as e:
            yield repr(e)
    raise RuntimeError('end')
def total():
    got = []
    try:
        for v in gen(): got.append(v)
    except RuntimeError as e:
        got.append(str(e))
    return got
def handler():
    try:
        raise ValueError('1')
    except KeyError:
        return 'wrong'
    except ValueError:
        try:
            raise KeyError('2')
        except KeyError as e:
            return repr(e)
def deep(n):
    if n == 0: raise Own('deep')
    return deep(n - 1)
def outer():
    try: deep(5)
    except ValueError as e: return repr(e)
def in_class():
    try:
        class A:
            raise ValueError('class body')
    except ValueError as e:
        return str(e)
print(loops(5), out); out.clear()
print(swallow(), again(), bare(), orelse(), out); out.clear()
print(managed(True), managed(False), out, switched(), total(), handler(), outer(), in_class())
for i in range(3):
    try:
        if i == 1: raise ValueError('top %d' % i)
        print('fine', i)
    except ValueError as e:
        print(e)
        continue
    finally:
        print('done', i)
try:
    raise 5
except TypeError as e:
    print(e)
try:
    raise ValueError('t')
except TypeError if False else ValueError as e:
    kept = e
print(repr(kept))
for n in (0, -1, -7): print(srepr(pi.n(n)), srepr((sqrt(2)*100).evalf(n)), (I*pi + 3).n(n), Rational(1, 3).n(n))
try:
    _sqrtdenest_rec(sqrt(-72*sqrt(2) - 158*sqrt(5)))
except StopIteration as e:
    print(type(e).__name__, e.args, isinstance(e, SqrtdenestStopIteration))
for a in ((55, 35, 0, 14, 1, 7), (0,), (0, 3), (3, 0), (0, 0, 5), (6, -4, 3), (Rational(1, 2), 3)): print(_split_gcd(*a))
