# Copied from mpmath 1.3.0 by oracle/gen_tables_mpmath.py. Do not edit.
# Copyright (c) 2005-2021 Fredrik Johansson and mpmath contributors;
# the licence is in licenses/MPMATH.
# From: calculus/differentiation, calculus/odes, calculus/approximation
from bisect import bisect
def iteritems(d):
    return d.items()
xrange = range


def difference(ctx, s, n):
    n = int(n)
    d = ctx.zero
    b = (-1) ** (n & 1)
    for k in xrange(n + 1):
        d += b * s[k]
        b = b * (k - n) // (k + 1)
    return d


def hsteps(ctx, f, x, n, prec, **options):
    singular = options.get('singular')
    addprec = options.get('addprec', 10)
    direction = options.get('direction', 0)
    workprec = (prec + 2 * addprec) * (n + 1)
    orig = ctx.prec
    try:
        ctx.prec = workprec
        h = options.get('h')
        if h is None:
            if options.get('relative'):
                hextramag = int(ctx.mag(x))
            else:
                hextramag = 0
            h = ctx.ldexp(1, -prec - addprec - hextramag)
        else:
            h = ctx.convert(h)
        direction = options.get('direction', 0)
        if direction:
            h *= ctx.sign(direction)
            steps = xrange(n + 1)
            norm = h
        else:
            steps = xrange(-n, n + 1, 2)
            norm = 2 * h
        if singular:
            x += 0.5 * h
        values = [f(x + k * h) for k in steps]
        return (values, norm, workprec)
    finally:
        ctx.prec = orig


def diff(ctx, f, x, n=1, **options):
    partial = False
    try:
        orders = list(n)
        x = list(x)
        partial = True
    except TypeError:
        pass
    if partial:
        x = [ctx.convert(_) for _ in x]
        return _partial_diff(ctx, f, x, orders, options)
    method = options.get('method', 'step')
    if n == 0 and method != 'quad' and (not options.get('singular')):
        return f(ctx.convert(x))
    prec = ctx.prec
    try:
        if method == 'step':
            values, norm, workprec = hsteps(ctx, f, x, n, prec, **options)
            ctx.prec = workprec
            v = ctx.difference(values, n) / norm ** n
        elif method == 'quad':
            ctx.prec += 10
            radius = ctx.convert(options.get('radius', 0.25))

            def g(t):
                rei = radius * ctx.expj(t)
                z = x + rei
                return f(z) / rei ** n
            d = ctx.quadts(g, [0, 2 * ctx.pi])
            v = d * ctx.factorial(n) / (2 * ctx.pi)
        else:
            raise ValueError('unknown method: %r' % method)
    finally:
        ctx.prec = prec
    return +v


def _partial_diff(ctx, f, xs, orders, options):
    if not orders:
        return f()
    if not sum(orders):
        return f(*xs)
    i = 0
    for i in range(len(orders)):
        if orders[i]:
            break
    order = orders[i]

    def fdiff_inner(*f_args):

        def inner(t):
            return f(*f_args[:i] + (t,) + f_args[i + 1:])
        return ctx.diff(inner, f_args[i], order, **options)
    orders[i] = 0
    return _partial_diff(ctx, fdiff_inner, xs, orders, options)


def diffs(ctx, f, x, n=None, **options):
    if n is None:
        n = ctx.inf
    else:
        n = int(n)
    if options.get('method', 'step') != 'step':
        k = 0
        while k < n + 1:
            yield ctx.diff(f, x, k, **options)
            k += 1
        return
    singular = options.get('singular')
    if singular:
        yield ctx.diff(f, x, 0, singular=True)
    else:
        yield f(ctx.convert(x))
    if n < 1:
        return
    if n == ctx.inf:
        A, B = (1, 2)
    else:
        A, B = (1, n + 1)
    while 1:
        callprec = ctx.prec
        y, norm, workprec = hsteps(ctx, f, x, B, callprec, **options)
        for k in xrange(A, B):
            try:
                ctx.prec = workprec
                d = ctx.difference(y, k) / norm ** k
            finally:
                ctx.prec = callprec
            yield (+d)
            if k >= n:
                return
        A, B = (B, int(A * 1.4 + 1))
        B = min(B, n)


def iterable_to_function(gen):
    gen = iter(gen)
    data = []

    def f(k):
        for i in xrange(len(data), k + 1):
            data.append(next(gen))
        return data[k]
    return f


def diffs_prod(ctx, factors):
    N = len(factors)
    if N == 1:
        for c in factors[0]:
            yield c
    else:
        u = iterable_to_function(ctx.diffs_prod(factors[:N // 2]))
        v = iterable_to_function(ctx.diffs_prod(factors[N // 2:]))
        n = 0
        while 1:
            s = u(n) * v(0)
            a = 1
            for k in xrange(1, n + 1):
                a = a * (n - k + 1) // k
                s += a * u(n - k) * v(k)
            yield s
            n += 1


def dpoly(n, _cache={}):
    if n in _cache:
        return _cache[n]
    if not _cache:
        _cache[0] = {(0,): 1}
    R = dpoly(n - 1)
    R = dict(((c + (0,), v) for c, v in iteritems(R)))
    Ra = {}
    for powers, count in iteritems(R):
        powers1 = (powers[0] + 1,) + powers[1:]
        if powers1 in Ra:
            Ra[powers1] += count
        else:
            Ra[powers1] = count
    for powers, count in iteritems(R):
        if not sum(powers):
            continue
        for k, p in enumerate(powers):
            if p:
                powers2 = powers[:k] + (p - 1, powers[k + 1] + 1) + powers[k + 2:]
                if powers2 in Ra:
                    Ra[powers2] += p * count
                else:
                    Ra[powers2] = p * count
    _cache[n] = Ra
    return _cache[n]


def diffs_exp(ctx, fdiffs):
    fn = iterable_to_function(fdiffs)
    f0 = ctx.exp(fn(0))
    yield f0
    i = 1
    while 1:
        s = ctx.mpf(0)
        for powers, c in iteritems(dpoly(i)):
            s += c * ctx.fprod((fn(k + 1) ** p for k, p in enumerate(powers) if p))
        yield (s * f0)
        i += 1


def differint(ctx, f, x, n=1, x0=0):
    m = max(int(ctx.ceil(ctx.re(n))) + 1, 1)
    r = m - n - 1
    g = lambda x: ctx.quad(lambda t: (x - t) ** r * f(t), [x0, x])
    return ctx.diff(g, x, m) / ctx.gamma(m - n)


def diffun(ctx, f, n=1, **options):
    if n == 0:
        return f

    def g(x):
        return ctx.diff(f, x, n, **options)
    return g


def taylor(ctx, f, x, n, **options):
    gen = enumerate(ctx.diffs(f, x, n, **options))
    if options.get('chop', True):
        return [ctx.chop(d) / ctx.factorial(i) for i, d in gen]
    else:
        return [d / ctx.factorial(i) for i, d in gen]


def pade(ctx, a, L, M):
    if len(a) < L + M + 1:
        raise ValueError('L+M+1 Coefficients should be provided')
    if M == 0:
        if L == 0:
            return ([ctx.one], [ctx.one])
        else:
            return (a[:L + 1], [ctx.one])
    A = ctx.matrix(M)
    for j in range(M):
        for i in range(min(M, L + j + 1)):
            A[j, i] = a[L + j - i]
    v = -ctx.matrix(a[L + 1:L + M + 1])
    x = ctx.lu_solve(A, v)
    q = [ctx.one] + list(x)
    p = [0] * (L + 1)
    for i in range(L + 1):
        s = a[i]
        for j in range(1, min(M, i) + 1):
            s += q[j] * a[i - j]
        p[i] = s
    return (p, q)


def ode_taylor(ctx, derivs, x0, y0, tol_prec, n):
    h = tol = ctx.ldexp(1, -tol_prec)
    dim = len(y0)
    xs = [x0]
    ys = [y0]
    x = x0
    y = y0
    orig = ctx.prec
    try:
        ctx.prec = orig * (1 + n)
        for i in range(n):
            fxy = derivs(x, y)
            y = [y[i] + h * fxy[i] for i in xrange(len(y))]
            x += h
            xs.append(x)
            ys.append(y)
        ser = [[] for d in range(dim)]
        for j in range(n + 1):
            s = [0] * dim
            b = (-1) ** (j & 1)
            k = 1
            for i in range(j + 1):
                for d in range(dim):
                    s[d] += b * ys[i][d]
                b = b * (j - k + 1) // -k
                k += 1
            scale = h ** (-j) / ctx.fac(j)
            for d in range(dim):
                s[d] = s[d] * scale
                ser[d].append(s[d])
    finally:
        ctx.prec = orig
    radius = ctx.one
    for ts in ser:
        if ts[-1]:
            radius = min(radius, ctx.nthroot(tol / abs(ts[-1]), n))
    radius /= 2
    return (ser, x0 + radius)


def odefun(ctx, F, x0, y0, tol=None, degree=None, method='taylor', verbose=False):
    if tol:
        tol_prec = int(-ctx.log(tol, 2)) + 10
    else:
        tol_prec = ctx.prec + 10
    degree = degree or 3 + int(3 * ctx.dps / 2.0)
    workprec = ctx.prec + 40
    try:
        len(y0)
        return_vector = True
    except TypeError:
        F_ = F
        F = lambda x, y: [F_(x, y[0])]
        y0 = [y0]
        return_vector = False
    ser, xb = ode_taylor(ctx, F, x0, y0, tol_prec, degree)
    series_boundaries = [x0, xb]
    series_data = [(ser, x0, xb)]

    def mpolyval(ser, a):
        return [ctx.polyval(s[::-1], a) for s in ser]

    def get_series(x):
        if x < x0:
            raise ValueError
        n = bisect(series_boundaries, x)
        if n < len(series_boundaries):
            return series_data[n - 1]
        while 1:
            ser, xa, xb = series_data[-1]
            if verbose:
                print('Computing Taylor series for [%f, %f]' % (xa, xb))
            y = mpolyval(ser, xb - xa)
            xa = xb
            ser, xb = ode_taylor(ctx, F, xb, y, tol_prec, degree)
            series_boundaries.append(xb)
            series_data.append((ser, xa, xb))
            if x <= xb:
                return series_data[-1]

    def interpolant(x):
        x = ctx.convert(x)
        orig = ctx.prec
        try:
            ctx.prec = workprec
            ser, xa, xb = get_series(x)
            y = mpolyval(ser, x - xa)
        finally:
            ctx.prec = orig
        if return_vector:
            return [+yk for yk in y]
        else:
            return +y[0]
    return interpolant


def chebcoeff(ctx, f, a, b, j, N):
    s = ctx.mpf(0)
    h = ctx.mpf(0.5)
    for k in range(1, N + 1):
        t = ctx.cospi((k - h) / N)
        s += f(t * (b - a) * h + (b + a) * h) * ctx.cospi(j * (k - h) / N)
    return 2 * s / N


def chebT(ctx, a=1, b=0):
    Tb = [1]
    yield Tb
    Ta = [b, a]
    while 1:
        yield Ta
        Tmp = [0] + [2 * a * t for t in Ta]
        for i, c in enumerate(Ta):
            Tmp[i] += 2 * b * c
        for i, c in enumerate(Tb):
            Tmp[i] -= c
        Ta, Tb = (Tmp, Ta)


def chebyfit(ctx, f, interval, N, error=False):
    a, b = ctx._as_points(interval)
    orig = ctx.prec
    try:
        ctx.prec = orig + int(N ** 0.5) + 20
        c = [chebcoeff(ctx, f, a, b, k, N) for k in range(N)]
        d = [ctx.zero] * N
        d[0] = -c[0] / 2
        h = ctx.mpf(0.5)
        T = chebT(ctx, ctx.mpf(2) / (b - a), ctx.mpf(-1) * (b + a) / (b - a))
        for k, Tk in zip(range(N), T):
            for i in range(len(Tk)):
                d[i] += c[k] * Tk[i]
        d = d[::-1]
        err = ctx.zero
        for k in range(N):
            x = ctx.cos(ctx.pi * k / N) * (b - a) * h + (b + a) * h
            err = max(err, abs(f(x) - ctx.polyval(d, x)))
    finally:
        ctx.prec = orig
    if error:
        return (d, +err)
    else:
        return d


def fourier(ctx, f, interval, N):
    interval = ctx._as_points(interval)
    a = interval[0]
    b = interval[-1]
    L = b - a
    cos_series = []
    sin_series = []
    cutoff = ctx.eps * 10
    for n in xrange(N + 1):
        m = 2 * n * ctx.pi / L
        an = 2 * ctx.quadgl(lambda t: f(t) * ctx.cos(m * t), interval) / L
        bn = 2 * ctx.quadgl(lambda t: f(t) * ctx.sin(m * t), interval) / L
        if n == 0:
            an /= 2
        if abs(an) < cutoff:
            an = ctx.zero
        if abs(bn) < cutoff:
            bn = ctx.zero
        cos_series.append(an)
        sin_series.append(bn)
    return (cos_series, sin_series)


def fourierval(ctx, series, interval, x):
    cs, ss = series
    ab = ctx._as_points(interval)
    a = interval[0]
    b = interval[-1]
    m = 2 * ctx.pi / (ab[-1] - ab[0])
    s = ctx.zero
    s += ctx.fsum((cs[n] * ctx.cos(m * n * x) for n in xrange(len(cs)) if cs[n]))
    s += ctx.fsum((ss[n] * ctx.sin(m * n * x) for n in xrange(len(ss)) if ss[n]))
    return s
