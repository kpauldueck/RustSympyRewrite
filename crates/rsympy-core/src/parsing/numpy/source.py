# Functions of numpy that only put others together. Those of numpy.testing
# begin with `testing_`.

class vectorize:
    def __init__(self, pyfunc, otypes=None, doc=None, excluded=None, cache=False, signature=None):
        self.pyfunc = pyfunc
        self.otypes = otypes
        self.excluded = excluded or set()

    def __call__(self, *args):
        import numpy
        free = [i for i in range(len(args)) if i not in self.excluded]
        arrays = numpy.broadcast_arrays(*[numpy.asarray(args[i]) for i in free])
        shape = arrays[0].shape
        columns = [a.ravel().tolist() if a.dtype == object else list(a.ravel()) for a in arrays]
        out = []
        for row in zip(*columns):
            given = list(args)
            for i, x in zip(free, row):
                given[i] = x
            out.append(self.pyfunc(*given))
        if not out:
            raise ValueError('cannot call `vectorize` on size 0 inputs unless `otypes` is set')
        if isinstance(out[0], tuple):
            return tuple(self._array([row[i] for row in out], shape, i) for i in range(len(out[0])))
        return self._array(out, shape, 0)

    def _array(self, out, shape, i):
        import numpy
        if self.otypes is not None:
            kind = self.otypes[i]
        else:
            # (the first result says which type)
            first = numpy.asarray(out[0])
            kind = first.dtype if first.ndim == 0 else object
        return numpy.array(out, dtype=kind).reshape(shape)

class ndindex:
    def __init__(self, *shape):
        if len(shape) == 1 and isinstance(shape[0], tuple):
            shape = shape[0]
        self.shape = shape

    def __iter__(self):
        import itertools
        return iter(list(itertools.product(*[range(n) for n in self.shape])))

class errstate:
    def __init__(self, **kwargs):
        pass

    def __enter__(self):
        return None

    def __exit__(self, *args):
        return False

class finfo:
    def __init__(self, dtype):
        import numpy
        if isinstance(dtype, (longdouble, clongdouble)) or dtype is longdouble or dtype is clongdouble:
            self.dtype, self.bits, self.nmant, self.precision, self.maxexp = longdouble, 128, 63, 18, 16384
            self.minexp = 2 - self.maxexp
            self.eps, self.resolution = longdouble(2.0**-63), longdouble(1)/longdouble(10**18)
            return
        if not isinstance(dtype, (type, str, numpy.dtype)):
            dtype = numpy.asarray(dtype).dtype
        self.dtype = numpy.dtype(dtype)
        self.bits = self.dtype.itemsize*8
        if self.dtype.kind == 'c':
            self.bits = self.bits//2
            self.dtype = numpy.dtype('float%d' % self.bits)
        if self.dtype.kind != 'f':
            raise ValueError('data type %r not inexact' % (dtype,))
        self.nmant, self.precision, self.maxexp = {
            16: (10, 3, 16), 32: (23, 6, 128), 64: (52, 15, 1024)}[self.bits]
        kind = self.dtype.type
        self.eps = kind(2.0**-self.nmant)
        self.epsneg = kind(2.0**(-self.nmant - 1))
        self.minexp = 2 - self.maxexp
        self.tiny = self.smallest_normal = kind(2.0**self.minexp)
        self.max = kind((2.0 - 2.0**-self.nmant)*2.0**(self.maxexp - 1))
        self.min = -self.max
        self.resolution = kind(10.0**-self.precision)

class iinfo:
    def __init__(self, dtype):
        import numpy
        self.dtype = numpy.dtype(dtype)
        self.kind = self.dtype.kind
        self.bits = self.dtype.itemsize*8
        if self.kind not in 'iu':
            raise ValueError('Invalid integer data type %r.' % self.kind)
        self.min = -2**(self.bits - 1) if self.kind == 'i' else 0
        self.max = 2**(self.bits - 1) - 1 if self.kind == 'i' else 2**self.bits - 1

def ndenumerate(arr):
    import numpy
    arr = numpy.asarray(arr)
    return iter([(i, arr[i]) for i in ndindex(arr.shape)])

def fromfunction(function, shape, dtype=float, **kwargs):
    import numpy
    return function(*indices(shape, dtype=dtype), **kwargs)

def indices(dimensions, dtype=int):
    import numpy
    dimensions = tuple(dimensions)
    n = len(dimensions)
    out = numpy.empty((n,) + dimensions, dtype=dtype)
    for i, dim in enumerate(dimensions):
        out[i] = numpy.arange(dim, dtype=dtype).reshape((1,)*i + (dim,) + (1,)*(n - i - 1))
    return out

def frompyfunc(func, nin, nout):
    return vectorize(func, otypes=[object]*nout)

def fromiter(iterable, dtype, count=-1):
    import numpy
    return numpy.array(list(iterable), dtype=dtype)

def ix_(*args):
    import numpy
    n = len(args)
    return tuple(numpy.asarray(a).reshape((1,)*k + (-1,) + (1,)*(n - k - 1)) for k, a in enumerate(args))

def block(arrays):
    import numpy
    def depth(a):
        return 1 + depth(a[0]) if isinstance(a, list) else 0
    def build(a, level):
        if isinstance(a, list):
            return numpy.concatenate([build(x, level + 1) for x in a], axis=-(most - level))
        a = numpy.asarray(a)
        while a.ndim < most:
            a = numpy.expand_dims(a, 0)
        return a
    def leaves(a):
        return [y for x in a for y in leaves(x)] if isinstance(a, list) else [numpy.ndim(a)]
    levels = depth(arrays)
    most = max([levels] + leaves(arrays))
    def shifted(a, level):
        if isinstance(a, list):
            return numpy.concatenate([shifted(x, level + 1) for x in a], axis=-(levels - level))
        return build(a, level)
    return shifted(arrays, 0)

def piecewise(x, condlist, funclist, *args, **kw):
    import numpy
    x = numpy.asarray(x)
    if numpy.isscalar(condlist) or (not isinstance(condlist[0], (list, numpy.ndarray)) and x.ndim != 0):
        condlist = [condlist]
    condlist = [numpy.asarray(c, dtype=bool) for c in condlist]
    n, m = len(condlist), len(funclist)
    if n == m - 1:
        rest = condlist[0]
        for c in condlist[1:]:
            rest = rest | c
        condlist.append(numpy.logical_not(rest))
    elif n != m:
        raise ValueError('with %d condition(s), either %d or %d functions are expected' % (n, n, n + 1))
    y = numpy.zeros_like(x)
    for cond, func in zip(condlist, funclist):
        if not callable(func):
            y[cond] = func
        else:
            vals = x[cond]
            if vals.size > 0:
                y[cond] = func(vals, *args, **kw)
    return y

def apply_along_axis(func1d, axis, arr, *args, **kwargs):
    import numpy
    arr = numpy.asarray(arr)
    moved = numpy.moveaxis(arr, axis, -1)
    out = [func1d(moved[i], *args, **kwargs) for i in ndindex(moved.shape[:-1])]
    out = numpy.array(out)
    return out.reshape(moved.shape[:-1] + out.shape[1:])

def moveaxis(a, source, destination):
    import numpy
    a = numpy.asarray(a)
    n = a.ndim
    order = [i for i in range(n) if i != source % n]
    order.insert(destination % n, source % n)
    return a.transpose(order)

def get_include():
    raise ModuleNotFoundError('the header files of numpy are not here')

def testing_assert_allclose(actual, desired, rtol=1e-07, atol=0, equal_nan=True, err_msg='', verbose=True):
    import numpy
    if not numpy.allclose(actual, desired, rtol=rtol, atol=atol, equal_nan=equal_nan):
        raise AssertionError('Not equal to tolerance rtol=%g, atol=%g' % (rtol, atol))

def testing_assert_array_equal(actual, desired, err_msg='', verbose=True):
    import numpy
    x, y = numpy.asarray(actual), numpy.asarray(desired)
    # (nan is where nan is)
    if not numpy.all((x == y) | ((x != x) & (y != y))):
        raise AssertionError('Arrays are not equal')

def testing_assert_equal(actual, desired, err_msg='', verbose=True):
    import numpy
    if not numpy.all(numpy.asarray(actual) == numpy.asarray(desired)):
        raise AssertionError('Items are not equal')

def testing_assert_almost_equal(actual, desired, decimal=7, err_msg='', verbose=True):
    import numpy
    if not numpy.all(abs(numpy.asarray(desired) - numpy.asarray(actual)) < 1.5*10.0**(-decimal)):
        raise AssertionError('Arrays are not almost equal to %d decimals' % decimal)

def testing_assert_array_almost_equal(actual, desired, decimal=6, err_msg='', verbose=True):
    testing_assert_almost_equal(actual, desired, decimal)

def testing_assert_(val, msg=''):
    if not val:
        raise AssertionError(msg)

def angle(z, deg=False):
    import numpy
    z = numpy.asanyarray(z)
    a = numpy.arctan2(z.imag, z.real) if z.dtype.kind == 'c' else numpy.arctan2(0, z)
    return a*(180/numpy.pi) if deg else a

class str_(str):
    pass

# (the 80 bits of x86: 64 of them for the digits)
class longdouble:
    def __init__(self, x=0):
        import mpmath
        with mpmath.workprec(64):
            self.v = +mpmath.mpf(x.v if isinstance(x, longdouble) else x)

    def _with(self, other, f):
        import mpmath
        with mpmath.workprec(64):
            return longdouble(f(self.v, longdouble(other).v))

    def __add__(self, other):
        return self._with(other, lambda a, b: a + b)

    def __sub__(self, other):
        return self._with(other, lambda a, b: a - b)

    def __mul__(self, other):
        return self._with(other, lambda a, b: a*b)

    def __truediv__(self, other):
        return self._with(other, lambda a, b: a/b)

    def __neg__(self):
        return longdouble(-self.v)

    def __float__(self):
        return float(self.v)

    def __eq__(self, other):
        return self.v == (other.v if isinstance(other, longdouble) else other)

    def _sympy_(self):
        from sympy import Float
        return Float(self.v, precision=64)

class clongdouble:
    def __init__(self, x=0):
        x = complex(x)
        self.real, self.imag = longdouble(x.real), longdouble(x.imag)

    def _sympy_(self):
        from sympy import I
        return self.real._sympy_() + self.imag._sympy_()*I

def metadata_version(distribution_name):
    import numpy
    if distribution_name != 'numpy':
        raise ModuleNotFoundError('No package metadata was found for ' + distribution_name)
    return numpy.__version__
