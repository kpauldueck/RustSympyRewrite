# Copied from mpmath 1.3.0 by oracle/gen_tables_mpmath.py. Do not edit.
# Copyright (c) 2005-2021 Fredrik Johansson and mpmath contributors;
# the licence is in licenses/MPMATH.
# From: ctx_base, ctx_mp, matrices/matrices
from operator import gt, lt
xrange = range


def nprint(ctx, x, n=6, **kwargs):
    print(ctx.nstr(x, n, **kwargs))


def chop(ctx, x, tol=None):
    if tol is None:
        tol = 100 * ctx.eps
    try:
        x = ctx.convert(x)
        absx = abs(x)
        if abs(x) < tol:
            return ctx.zero
        if ctx._is_complex_type(x):
            part_tol = max(tol, absx * tol)
            if abs(x.imag) < part_tol:
                return x.real
            if abs(x.real) < part_tol:
                return ctx.mpc(0, x.imag)
    except TypeError:
        if isinstance(x, ctx.matrix):
            return x.apply(lambda a: ctx.chop(a, tol))
        if hasattr(x, '__iter__'):
            return [ctx.chop(a, tol) for a in x]
    return x


def almosteq(ctx, s, t, rel_eps=None, abs_eps=None):
    t = ctx.convert(t)
    if abs_eps is None and rel_eps is None:
        rel_eps = abs_eps = ctx.ldexp(1, -ctx.prec + 4)
    if abs_eps is None:
        abs_eps = rel_eps
    elif rel_eps is None:
        rel_eps = abs_eps
    diff = abs(s - t)
    if diff <= abs_eps:
        return True
    abss = abs(s)
    abst = abs(t)
    if abss < abst:
        err = diff / abst
    else:
        err = diff / abss
    return err <= rel_eps


def arange(ctx, *args):
    if not len(args) <= 3:
        raise TypeError('arange expected at most 3 arguments, got %i' % len(args))
    if not len(args) >= 1:
        raise TypeError('arange expected at least 1 argument, got %i' % len(args))
    a = 0
    dt = 1
    if len(args) == 1:
        b = args[0]
    elif len(args) >= 2:
        a = args[0]
        b = args[1]
    if len(args) == 3:
        dt = args[2]
    a, b, dt = (ctx.mpf(a), ctx.mpf(b), ctx.mpf(dt))
    assert a + dt != a, 'dt is too small and would cause an infinite loop'
    if a > b:
        if dt > 0:
            return []
        op = gt
    else:
        if dt < 0:
            return []
        op = lt
    result = []
    i = 0
    t = a
    while 1:
        t = a + dt * i
        i += 1
        if op(t, b):
            result.append(t)
        else:
            break
    return result


def linspace(ctx, *args, **kwargs):
    if len(args) == 3:
        a = ctx.mpf(args[0])
        b = ctx.mpf(args[1])
        n = int(args[2])
    elif len(args) == 2:
        assert hasattr(args[0], '_mpi_')
        a = args[0].a
        b = args[0].b
        n = int(args[1])
    else:
        raise TypeError('linspace expected 2 or 3 arguments, got %i' % len(args))
    if n < 1:
        raise ValueError('n must be greater than 0')
    if not 'endpoint' in kwargs or kwargs['endpoint']:
        if n == 1:
            return [ctx.mpf(a)]
        step = (b - a) / ctx.mpf(n - 1)
        y = [i * step + a for i in xrange(n)]
        y[-1] = b
    else:
        step = (b - a) / ctx.mpf(n)
        y = [i * step + a for i in xrange(n)]
    return y


def sum_accurately(ctx, terms, check_step=1):
    prec = ctx.prec
    try:
        extraprec = 10
        while 1:
            ctx.prec = prec + extraprec + 5
            max_mag = ctx.ninf
            s = ctx.zero
            k = 0
            for term in terms():
                s += term
                if not k % check_step and term:
                    term_mag = ctx.mag(term)
                    max_mag = max(max_mag, term_mag)
                    sum_mag = ctx.mag(s)
                    if sum_mag - term_mag > ctx.prec:
                        break
                k += 1
            cancellation = max_mag - sum_mag
            if cancellation != cancellation:
                break
            if cancellation < extraprec or ctx._fixed_precision:
                break
            extraprec += min(ctx.prec, cancellation)
        return s
    finally:
        ctx.prec = prec


def mul_accurately(ctx, factors, check_step=1):
    prec = ctx.prec
    try:
        extraprec = 10
        while 1:
            ctx.prec = prec + extraprec + 5
            max_mag = ctx.ninf
            one = ctx.one
            s = one
            k = 0
            for factor in factors():
                s *= factor
                term = factor - one
                if not k % check_step:
                    term_mag = ctx.mag(term)
                    max_mag = max(max_mag, term_mag)
                    sum_mag = ctx.mag(s - one)
                    if -term_mag > ctx.prec:
                        break
                k += 1
            cancellation = max_mag - sum_mag
            if cancellation != cancellation:
                break
            if cancellation < extraprec or ctx._fixed_precision:
                break
            extraprec += min(ctx.prec, cancellation)
        return s
    finally:
        ctx.prec = prec


def maxcalls(ctx, f, N):
    counter = [0]

    def f_maxcalls_wrapped(*args, **kwargs):
        counter[0] += 1
        if counter[0] > N:
            raise ctx.NoConvergence('maxcalls: function evaluated %i times' % N)
        return f(*args, **kwargs)
    return f_maxcalls_wrapped


def memoize(ctx, f):
    f_cache = {}

    def f_cached(*args, **kwargs):
        if kwargs:
            key = (args, tuple(kwargs.items()))
        else:
            key = args
        prec = ctx.prec
        if key in f_cache:
            cprec, cvalue = f_cache[key]
            if cprec >= prec:
                return +cvalue
        value = f(*args, **kwargs)
        f_cache[key] = (prec, value)
        return value
    f_cached.__name__ = f.__name__
    return f_cached


def _re(ctx, x):
    if hasattr(x, 'real'):
        return x.real
    return x


def _im(ctx, x):
    if hasattr(x, 'imag'):
        return x.imag
    return ctx.zero


def bad_domain(ctx, msg):
    raise ValueError(msg)


def warn(ctx, msg):
    print('Warning:', msg)


def fprod(ctx, factors):
    orig = ctx.prec
    try:
        v = ctx.one
        for p in factors:
            v *= p
    finally:
        ctx.prec = orig
    return +v


def absmin(ctx, x):
    return abs(ctx.convert(x))


def absmax(ctx, x):
    return abs(ctx.convert(x))


def _is_real_type(ctx, x):
    if hasattr(x, '_mpc_') or type(x) is complex:
        return False
    return True


def _is_complex_type(ctx, x):
    if hasattr(x, '_mpc_') or type(x) is complex:
        return True
    return False


def eye(ctx, n, **kwargs):
    A = ctx.matrix(n, **kwargs)
    for i in xrange(n):
        A[i, i] = 1
    return A


def diag(ctx, diagonal, **kwargs):
    A = ctx.matrix(len(diagonal), **kwargs)
    for i in xrange(len(diagonal)):
        A[i, i] = diagonal[i]
    return A


def zeros(ctx, *args, **kwargs):
    if len(args) == 1:
        m = n = args[0]
    elif len(args) == 2:
        m = args[0]
        n = args[1]
    else:
        raise TypeError('zeros expected at most 2 arguments, got %i' % len(args))
    A = ctx.matrix(m, n, **kwargs)
    for i in xrange(m):
        for j in xrange(n):
            A[i, j] = 0
    return A


def ones(ctx, *args, **kwargs):
    if len(args) == 1:
        m = n = args[0]
    elif len(args) == 2:
        m = args[0]
        n = args[1]
    else:
        raise TypeError('ones expected at most 2 arguments, got %i' % len(args))
    A = ctx.matrix(m, n, **kwargs)
    for i in xrange(m):
        for j in xrange(n):
            A[i, j] = 1
    return A


def hilbert(ctx, m, n=None):
    if n is None:
        n = m
    A = ctx.matrix(m, n)
    for i in xrange(m):
        for j in xrange(n):
            A[i, j] = ctx.one / (i + j + 1)
    return A


def randmatrix(ctx, m, n=None, min=0, max=1, **kwargs):
    if not n:
        n = m
    A = ctx.matrix(m, n, **kwargs)
    for i in xrange(m):
        for j in xrange(n):
            A[i, j] = ctx.rand() * (max - min) + min
    return A


def swap_row(ctx, A, i, j):
    if i == j:
        return
    if isinstance(A, ctx.matrix):
        for k in xrange(A.cols):
            A[i, k], A[j, k] = (A[j, k], A[i, k])
    elif isinstance(A, list):
        A[i], A[j] = (A[j], A[i])
    else:
        raise TypeError('could not interpret type')


def extend(ctx, A, b):
    if not isinstance(A, ctx.matrix):
        raise TypeError('A should be a type of ctx.matrix')
    if A.rows != len(b):
        raise ValueError('Value should be equal to len(b)')
    A = A.copy()
    A.cols += 1
    for i in xrange(A.rows):
        A[i, A.cols - 1] = b[i]
    return A


def norm(ctx, x, p=2):
    try:
        iter(x)
    except TypeError:
        return ctx.absmax(x)
    if type(p) is not int:
        p = ctx.convert(p)
    if p == ctx.inf:
        return max((ctx.absmax(i) for i in x))
    elif p == 1:
        return ctx.fsum(x, absolute=1)
    elif p == 2:
        return ctx.sqrt(ctx.fsum(x, absolute=1, squared=1))
    elif p > 1:
        return ctx.nthroot(ctx.fsum((abs(i) ** p for i in x)), p)
    else:
        raise ValueError('p has to be >= 1')


def mnorm(ctx, A, p=1):
    A = ctx.matrix(A)
    if type(p) is not int:
        if type(p) is str and 'frobenius'.startswith(p.lower()):
            return ctx.norm(A, 2)
        p = ctx.convert(p)
    m, n = (A.rows, A.cols)
    if p == 1:
        return max((ctx.fsum((A[i, j] for i in xrange(m)), absolute=1) for j in xrange(n)))
    elif p == ctx.inf:
        return max((ctx.fsum((A[i, j] for j in xrange(n)), absolute=1) for i in xrange(m)))
    else:
        raise NotImplementedError('matrix p-norm for arbitrary p')
