# Functions of numpy that only put others together. Those of another module
# begin with its name: `testing_`, `linalg_`, `exceptions_`. Those of `_written`
# are for the sources that `oracle/gen_tables_numpy_sources.py` copies, and for
# scipy's.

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

class printoptions:
    def __init__(self, **options):
        self.options = options

    def __enter__(self):
        import numpy
        self.before = numpy.get_printoptions()
        numpy.set_printoptions(**self.options)
        return numpy.get_printoptions()

    def __exit__(self, *args):
        import numpy
        numpy.set_printoptions(**self.before)

typecodes = {'Character': 'c', 'Integer': 'bhilqnp', 'UnsignedInteger': 'BHILQNP', 'Float': 'efdg', 'Complex': 'FDG', 'AllInteger': 'bBhHiIlLqQnNpP', 'AllFloat': 'efdgFDG', 'Datetime': 'Mm', 'All': '?bhilqnpBHILQNPefdgFDGSUVOMm'}

class _grid:
    def __init__(self, sparse):
        self.sparse = sparse

    def __getitem__(self, key):
        import numpy
        alone = isinstance(key, slice)
        rows = []
        for k in [key] if alone else key:
            start = 0 if k.start is None else k.start
            step = 1 if k.step is None else k.step
            if isinstance(step, complex):
                rows.append(numpy.linspace(start, k.stop, int(abs(step))))
            else:
                rows.append(numpy.arange(start, k.stop, step))
        if alone:
            return rows[0]
        if self.sparse:
            return tuple(r.reshape([-1 if i == j else 1 for j in range(len(rows))]) for i, r in enumerate(rows))
        return numpy.array(numpy.meshgrid(*rows, indexing='ij'))

mgrid = _grid(False)
ogrid = _grid(True)

def asarray_chkfinite(a, dtype=None, order=None):
    import numpy
    a = numpy.asarray(a, dtype=dtype)
    if a.dtype.char in typecodes['AllFloat'] and not numpy.isfinite(a).all():
        raise ValueError('array must not contain infs or NaNs')
    return a

def iterable(y):
    try:
        iter(y)
    except TypeError:
        return False
    return True

def issubdtype(arg1, arg2):
    import numpy
    if not (isinstance(arg1, type) and issubclass(arg1, numpy.generic)):
        arg1 = numpy.dtype(arg1).type
    if not (isinstance(arg2, type) and issubclass(arg2, numpy.generic)):
        arg2 = numpy.dtype(arg2).type
    return issubclass(arg1, arg2)

def iscomplexobj(x):
    import numpy
    return numpy.asarray(x).dtype.kind == 'c'

def isrealobj(x):
    return not iscomplexobj(x)

def promote_types(type1, type2):
    import numpy
    return numpy.result_type(numpy.dtype(type1), numpy.dtype(type2))

def _each(f, *args):
    import numpy
    arrays = numpy.broadcast_arrays(*[numpy.asarray(a, dtype=float) for a in args])
    r = numpy.array([f(*row) for row in zip(*[a.ravel().tolist() for a in arrays])], dtype=float).reshape(arrays[0].shape)
    return r if r.ndim else r[()]

def nextafter(x1, x2):
    import math
    return _each(math.nextafter, x1, x2)

def frexp(x):
    import math
    import numpy
    return _each(lambda x: math.frexp(x)[0], x), numpy.asarray(_each(lambda x: math.frexp(x)[1], x)).astype(numpy.int32)[()]

def cumprod(a, axis=None, dtype=None):
    import numpy
    a = numpy.asarray(a, dtype=dtype)
    if a.dtype.kind == 'b':
        a = a.astype(int)
    if axis is None:
        a, axis = a.ravel(), 0
    return numpy.multiply.accumulate(a, axis)

def argwhere(a):
    import numpy
    return numpy.array(numpy.nonzero(a)).T

def cumulative_sum(x, /, *, axis=None, dtype=None, out=None, include_initial=False):
    import numpy
    x = numpy.atleast_1d(x)
    if axis is None:
        if x.ndim >= 2:
            raise ValueError('For arrays which have more than one dimension ``axis`` argument is required.')
        axis = 0
    r = numpy.cumsum(x, axis=axis)
    if dtype is not None:
        r = r.astype(dtype)
    if include_initial:
        shape = list(x.shape)
        shape[axis] = 1
        r = numpy.concatenate([numpy.zeros(shape, dtype=r.dtype), r], axis=axis)
    return r

def searchsorted(a, v, side='left', sorter=None):
    import bisect
    import numpy
    a = numpy.asarray(a)
    if sorter is not None:
        a = a[sorter]
    a = a.tolist()
    find = {'left': bisect.bisect_left, 'right': bisect.bisect_right, 'l': bisect.bisect_left, 'r': bisect.bisect_right}[side]
    v = numpy.asarray(v)
    r = numpy.array([find(a, x) for x in v.ravel().tolist()], dtype=int).reshape(v.shape)
    return r if r.ndim else r[()]

def unique(ar, return_index=False, return_inverse=False, return_counts=False):
    import numpy
    ar = numpy.asarray(ar)
    flat = ar.ravel()
    order = numpy.argsort(flat, kind='stable')
    s = flat[order]
    n = len(s)
    new = numpy.concatenate(([True], s[1:] != s[:-1])) if n else numpy.zeros(0, dtype=bool)
    out = [s[new]]
    if return_index:
        out.append(order[new])
    if return_inverse:
        inverse = numpy.empty(n, dtype=int)
        inverse[order] = numpy.cumsum(new) - 1
        out.append(inverse.reshape(ar.shape))
    if return_counts:
        out.append(numpy.diff(numpy.append(numpy.nonzero(new)[0], n)))
    return out[0] if len(out) == 1 else tuple(out)

def astype(x, dtype, /, *, copy=True, device=None):
    return x.astype(dtype, copy=copy)

def isdtype(dtype, kind):
    import numpy
    kinds = {'bool': 'b', 'signed integer': 'i', 'unsigned integer': 'u', 'integral': 'iu', 'real floating': 'f', 'complex floating': 'c', 'numeric': 'iufc'}
    for k in kind if isinstance(kind, tuple) else (kind,):
        if isinstance(k, str):
            if k not in kinds:
                raise ValueError(f"kind argument is a string, but {k!r} is not a known kind name.")
            if numpy.dtype(dtype).kind in kinds[k]:
                return True
        elif numpy.dtype(dtype) == numpy.dtype(k):
            return True
    return False

def _written__native():
    from numpy import _native
    return _native

def _written_norm_of(x, ord, axis, keepdims):
    import numpy
    if x.dtype.kind not in 'fc':
        x = x.astype(float)
    if axis is None:
        axis = tuple(range(x.ndim))
    elif not isinstance(axis, tuple):
        axis = (axis,)
    a = abs(x)
    inf = float('inf')
    if len(axis) == 1:
        axis = axis[0]
        if ord == inf:
            return a.max(axis=axis, keepdims=keepdims)
        if ord == -inf:
            return a.min(axis=axis, keepdims=keepdims)
        if ord == 0:
            return (x != 0).astype(float).sum(axis=axis, keepdims=keepdims)
        if isinstance(ord, str):
            raise ValueError(f"Invalid norm order '{ord}' for vectors")
        if ord == 1:
            return a.sum(axis=axis, keepdims=keepdims)
        return (a**ord).sum(axis=axis, keepdims=keepdims)**(1/ord)
    if len(axis) != 2:
        raise ValueError('Improper number of dimensions to norm.')
    if x.ndim != 2 or axis not in ((0, 1), (-2, -1)) or keepdims:
        _written__native().not_ported('numpy.linalg.norm along these axes')
    if ord in (1, -1, inf, -inf):
        sums = a.sum(axis=0 if abs(ord) == 1 else 1)
        return sums.max() if ord > 0 else sums.min()
    if ord in ('fro', 'f'):
        return numpy.sqrt((a**2).sum())
    if ord in (2, -2, 'nuc'):
        s = _written__native().svd(x)[1]
        return s.sum() if ord == 'nuc' else s.max() if ord == 2 else s.min()
    raise ValueError('Invalid norm order for matrices.')

def linalg_lstsq(a, b, rcond=None):
    import numpy
    a, b = numpy.asarray(a), numpy.asarray(b)
    is_1d = b.ndim == 1
    if is_1d:
        b = b[:, None]
    if a.ndim != 2 or b.ndim != 2:
        raise numpy.linalg.LinAlgError(f'{a.ndim if a.ndim != 2 else b.ndim}-dimensional array given. Array must be two-dimensional')
    m, n = a.shape
    if m != b.shape[0]:
        raise numpy.linalg.LinAlgError('Incompatible dimensions')
    if a.dtype.kind == 'c' or b.dtype.kind == 'c' or a.size == 0:
        _written__native().not_ported('numpy.linalg.lstsq of such a matrix')
    x, rank, s = _written__native().lstsq(a, b, float(numpy.finfo(float).eps*max(n, m) if rcond is None else rcond))
    resids = ((b - a @ x)**2).sum(axis=0) if rank == n and m > n else numpy.array([], dtype=float)
    return x.squeeze(axis=-1) if is_1d else x, resids, numpy.int32(rank), s

def append(arr, values, axis=None):
    import numpy
    arr = numpy.asanyarray(arr)
    if axis is None:
        return numpy.concatenate((arr.ravel(), numpy.ravel(values)))
    return numpy.concatenate((arr, values), axis=axis)

def convolve(a, v, mode='full'):
    import numpy
    a, v = numpy.array(a, ndmin=1), numpy.array(v, ndmin=1)
    if len(v) > len(a):
        a, v = v, a
    if len(a) == 0:
        raise ValueError('a cannot be empty')
    if len(v) == 0:
        raise ValueError('v cannot be empty')
    n, m = len(a), len(v)
    v = v[::-1]
    # (each sum is a dot product, as in C)
    out = numpy.array([numpy.dot(a[max(0, k - m + 1):k + 1], v[max(0, m - 1 - k):m - 1 - k + n]) for k in range(n + m - 1)])
    if mode in ('full', 2):
        return out
    if mode in ('same', 1):
        start = (m - 1)//2
        return out[start:start + n]
    if mode in ('valid', 0):
        return out[m - 1:n]
    raise ValueError(f"mode must be one of 'valid', 'same', or 'full' (got {mode!r})")

def column_stack(tup):
    import numpy
    arrays = [numpy.asanyarray(v) for v in tup]
    return numpy.concatenate([a if a.ndim >= 2 else numpy.array(a, ndmin=2).T for a in arrays], 1)

def _written_normalize_axis_tuple(axis, ndim, argname=None, allow_duplicate=False):
    if not isinstance(axis, (tuple, list)):
        axis = [axis]
    out = []
    for ax in axis:
        if not -ndim <= ax < ndim:
            raise ValueError(f"{argname + ': ' if argname else ''}axis {ax} is out of bounds for array of dimension {ndim}")
        out.append(ax % ndim)
    if len(set(out)) != len(out):
        raise ValueError('repeated axis' + (f' in `{argname}` argument' if argname else ''))
    return tuple(out)

def _written_normalize_axis_index(axis, ndim, msg_prefix=None):
    return _written_normalize_axis_tuple(axis, ndim, msg_prefix)[0]

def tri(N, M=None, k=0, dtype=float):
    import numpy
    M = N if M is None else M
    return numpy.array([[j <= i + k for j in range(M)] for i in range(N)], dtype=bool).reshape((N, M)).astype(dtype)

def tril(m, k=0):
    import numpy
    m = numpy.asanyarray(m)
    return numpy.where(tri(*m.shape[-2:], k=k, dtype=bool), m, numpy.zeros(1, m.dtype))

def triu(m, k=0):
    import numpy
    m = numpy.asanyarray(m)
    return numpy.where(tri(*m.shape[-2:], k=k - 1, dtype=bool), numpy.zeros(1, m.dtype), m)

def flip(m, axis=None):
    import numpy
    m = numpy.asarray(m)
    axes = range(m.ndim) if axis is None else _written_normalize_axis_tuple(axis, m.ndim)
    return m[tuple(slice(None, None, -1) if i in axes else slice(None) for i in range(m.ndim))]

def _written__to_real_if_imag_zero(w, t):
    if w.dtype.kind == 'c' and t.dtype.kind != 'c' and (w.imag == 0.0).all():
        return w.real
    return w

def _written_compiled_interp(x, xp, fp, left=None, right=None, to=float):
    import bisect
    import numpy
    x, xp, fp = numpy.asarray(x, dtype=float), numpy.array(xp, dtype=float, ndmin=1), numpy.array(fp, dtype=to, ndmin=1)
    if len(xp) == 0:
        raise ValueError('array of sample points is empty')
    if len(xp) != len(fp):
        raise ValueError('fp and xp are not of the same length.')
    xs, ys = xp.tolist(), fp.tolist()
    n = len(xs)
    left = ys[0] if left is None else left
    right = ys[-1] if right is None else right

    def part(t, x0, x1, y0, y1):
        slope = (y1 - y0)/(x1 - x0) if x1 != x0 else (y1 - y0)*float('inf')
        r = slope*(t - x0) + y0
        if r != r:
            r = slope*(t - x1) + y1
            if r != r and y0 == y1:
                r = y0
        return r

    def one(t):
        if t != t:
            return t
        j = bisect.bisect_right(xs, t) - 1
        if j == -1:
            return left
        if t > xs[-1]:
            return right
        if j == n - 1 or xs[j] == t:
            return ys[j]
        if to is float:
            return part(t, xs[j], xs[j + 1], ys[j], ys[j + 1])
        a, b = ys[j], ys[j + 1]
        return complex(part(t, xs[j], xs[j + 1], a.real, b.real), part(t, xs[j], xs[j + 1], a.imag, b.imag))
    r = numpy.array([one(t) for t in x.ravel().tolist()], dtype=to).reshape(x.shape)
    return r if r.ndim else r[()]

def _written_compiled_interp_complex(x, xp, fp, left=None, right=None):
    return _written_compiled_interp(x, xp, fp, left, right, complex)

def metadata_version(distribution_name):
    import numpy
    if distribution_name != 'numpy':
        raise ModuleNotFoundError('No package metadata was found for ' + distribution_name)
    return numpy.__version__
