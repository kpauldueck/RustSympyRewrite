# Copied from mpmath 1.3.0 by oracle/gen_tables_mpmath.py. Do not edit.
# Copyright (c) 2005-2021 Fredrik Johansson and mpmath contributors;
# the licence is in licenses/MPMATH.
# From: calculus/extrapolation
izip = zip
xrange = range


def richardson(ctx, seq):
    if len(seq) < 3:
        raise ValueError('seq should be of minimum length 3')
    if ctx.sign(seq[-1] - seq[-2]) != ctx.sign(seq[-2] - seq[-3]):
        seq = seq[::2]
    N = len(seq) // 2 - 1
    s = ctx.zero
    c = (-1) ** N * N ** N / ctx.mpf(ctx._ifac(N))
    maxc = 1
    for k in xrange(N + 1):
        s += c * seq[N + k]
        maxc = max(abs(c), maxc)
        c *= (k - N) * ctx.mpf(k + N + 1) ** N
        c /= (1 + k) * ctx.mpf(k + N) ** N
    return (s, maxc)


def shanks(ctx, seq, table=None, randomized=False):
    if len(seq) < 2:
        raise ValueError('seq should be of minimum length 2')
    if table:
        START = len(table)
    else:
        START = 0
        table = []
    STOP = len(seq) - 1
    if STOP & 1:
        STOP -= 1
    one = ctx.one
    eps = +ctx.eps
    if randomized:
        from random import Random
        rnd = Random()
        rnd.seed(START)
    for i in xrange(START, STOP):
        row = []
        for j in xrange(i + 1):
            if j == 0:
                a, b = (0, seq[i + 1] - seq[i])
            else:
                if j == 1:
                    a = seq[i]
                else:
                    a = table[i - 1][j - 2]
                b = row[j - 1] - table[i - 1][j - 1]
            if not b:
                if randomized:
                    b = (1 + rnd.getrandbits(10)) * eps
                elif i & 1:
                    return table[:-1]
                else:
                    return table
            row.append(a + one / b)
        table.append(row)
    return table


class levin_class:

    def __init__(self, method='levin', variant='u'):
        self.variant = variant
        self.n = 0
        self.a0 = 0
        self.theta = 1
        self.A = []
        self.B = []
        self.last = 0
        self.last_s = False
        if method == 'levin':
            self.factor = self.factor_levin
        elif method == 'sidi':
            self.factor = self.factor_sidi
        else:
            raise ValueError('levin: unknown method "%s"' % method)

    def factor_levin(self, i):
        return (self.theta + i) * (self.theta + self.n - 1) ** (self.n - i - 2) / self.ctx.mpf(self.theta + self.n) ** (self.n - i - 1)

    def factor_sidi(self, i):
        return (self.theta + self.n - 1) * (self.theta + self.n - 2) / self.ctx.mpf((self.theta + 2 * self.n - i - 2) * (self.theta + 2 * self.n - i - 3))

    def run(self, s, a0, a1=0):
        if self.variant == 't':
            w = a0
        elif self.variant == 'u':
            w = a0 * (self.theta + self.n)
        elif self.variant == 'v':
            w = a0 * a1 / (a0 - a1)
        else:
            assert False, 'unknown variant'
        if w == 0:
            raise ValueError('levin: zero weight')
        self.A.append(s / w)
        self.B.append(1 / w)
        for i in range(self.n - 1, -1, -1):
            if i == self.n - 1:
                f = 1
            else:
                f = self.factor(i)
            self.A[i] = self.A[i + 1] - f * self.A[i]
            self.B[i] = self.B[i + 1] - f * self.B[i]
        self.n += 1

    def update_psum(self, S):
        if self.variant != 'v':
            if self.n == 0:
                self.run(S[0], S[0])
            while self.n < len(S):
                self.run(S[self.n], S[self.n] - S[self.n - 1])
        else:
            if len(S) == 1:
                self.last = 0
                return (S[0], abs(S[0]))
            if self.n == 0:
                self.a1 = S[1] - S[0]
                self.run(S[0], S[0], self.a1)
            while self.n < len(S) - 1:
                na1 = S[self.n + 1] - S[self.n]
                self.run(S[self.n], self.a1, na1)
                self.a1 = na1
        value = self.A[0] / self.B[0]
        err = abs(value - self.last)
        self.last = value
        return (value, err)

    def update(self, X):
        if self.variant != 'v':
            if self.n == 0:
                self.s = X[0]
                self.run(self.s, X[0])
            while self.n < len(X):
                self.s += X[self.n]
                self.run(self.s, X[self.n])
        else:
            if len(X) == 1:
                self.last = 0
                return (X[0], abs(X[0]))
            if self.n == 0:
                self.s = X[0]
                self.run(self.s, X[0], X[1])
            while self.n < len(X) - 1:
                self.s += X[self.n]
                self.run(self.s, X[self.n], X[self.n + 1])
        value = self.A[0] / self.B[0]
        err = abs(value - self.last)
        self.last = value
        return (value, err)

    def step_psum(self, s):
        if self.variant != 'v':
            if self.n == 0:
                self.last_s = s
                self.run(s, s)
            else:
                self.run(s, s - self.last_s)
                self.last_s = s
        else:
            if isinstance(self.last_s, bool):
                self.last_s = s
                self.last_w = s
                self.last = 0
                return (s, abs(s))
            na1 = s - self.last_s
            self.run(self.last_s, self.last_w, na1)
            self.last_w = na1
            self.last_s = s
        value = self.A[0] / self.B[0]
        err = abs(value - self.last)
        self.last = value
        return (value, err)

    def step(self, x):
        if self.variant != 'v':
            if self.n == 0:
                self.s = x
                self.run(self.s, x)
            else:
                self.s += x
                self.run(self.s, x)
        else:
            if isinstance(self.last_s, bool):
                self.last_s = x
                self.s = 0
                self.last = 0
                return (x, abs(x))
            self.s += self.last_s
            self.run(self.s, self.last_s, x)
            self.last_s = x
        value = self.A[0] / self.B[0]
        err = abs(value - self.last)
        self.last = value
        return (value, err)


def levin(ctx, method='levin', variant='u'):
    L = levin_class(method=method, variant=variant)
    L.ctx = ctx
    return L


class cohen_alt_class:

    def __init__(self):
        self.last = 0

    def update(self, A):
        n = len(A)
        d = (3 + self.ctx.sqrt(8)) ** n
        d = (d + 1 / d) / 2
        b = -self.ctx.one
        c = -d
        s = 0
        for k in xrange(n):
            c = b - c
            if k % 2 == 0:
                s = s + c * A[k]
            else:
                s = s - c * A[k]
            b = 2 * (k + n) * (k - n) * b / ((2 * k + 1) * (k + self.ctx.one))
        value = s / d
        err = abs(value - self.last)
        self.last = value
        return (value, err)

    def update_psum(self, S):
        n = len(S)
        d = (3 + self.ctx.sqrt(8)) ** n
        d = (d + 1 / d) / 2
        b = self.ctx.one
        s = 0
        for k in xrange(n):
            b = 2 * (n + k) * (n - k) * b / ((2 * k + 1) * (k + self.ctx.one))
            s += b * S[k]
        value = s / d
        err = abs(value - self.last)
        self.last = value
        return (value, err)


def cohen_alt(ctx):
    L = cohen_alt_class()
    L.ctx = ctx
    return L


def sumap(ctx, f, interval, integral=None, error=False):
    prec = ctx.prec
    try:
        ctx.prec += 10
        a, b = interval
        if b != ctx.inf:
            raise ValueError('b should be equal to ctx.inf')
        g = lambda x: f(x + a)
        if integral is None:
            i1, err1 = ctx.quad(g, [0, ctx.inf], error=True)
        else:
            i1, err1 = (integral, 0)
        j = ctx.j
        p = ctx.pi * 2
        if ctx._is_real_type(i1):
            h = lambda t: -2 * ctx.im(g(j * t)) / ctx.expm1(p * t)
        else:
            h = lambda t: j * (g(j * t) - g(-j * t)) / ctx.expm1(p * t)
        i2, err2 = ctx.quad(h, [0, ctx.inf], error=True)
        err = err1 + err2
        v = i1 + i2 + 0.5 * g(ctx.mpf(0))
    finally:
        ctx.prec = prec
    if error:
        return (+v, err)
    return +v


def sumem(ctx, f, interval, tol=None, reject=10, integral=None, adiffs=None, bdiffs=None, verbose=False, error=False, _fast_abort=False):
    tol = tol or +ctx.eps
    interval = ctx._as_points(interval)
    a = ctx.convert(interval[0])
    b = ctx.convert(interval[-1])
    err = ctx.zero
    prev = 0
    M = 10000
    if a == ctx.ninf:
        adiffs = (0 for n in xrange(M))
    else:
        adiffs = adiffs or ctx.diffs(f, a)
    if b == ctx.inf:
        bdiffs = (0 for n in xrange(M))
    else:
        bdiffs = bdiffs or ctx.diffs(f, b)
    orig = ctx.prec
    try:
        ctx.prec += 10
        s = ctx.zero
        for k, (da, db) in enumerate(izip(adiffs, bdiffs)):
            if k & 1:
                term = (db - da) * ctx.bernoulli(k + 1) / ctx.factorial(k + 1)
                mag = abs(term)
                if verbose:
                    print('term', k, 'magnitude =', ctx.nstr(mag))
                if k > 4 and mag < tol:
                    s += term
                    break
                elif k > 4 and abs(prev) / mag < reject:
                    err += mag
                    if _fast_abort:
                        return [s, (s, err)][error]
                    if verbose:
                        print('Failed to converge')
                    break
                else:
                    s += term
                prev = term
        if a != ctx.ninf:
            s += f(a) / 2
        if b != ctx.inf:
            s += f(b) / 2
        if verbose:
            print('Integrating f(x) from x = %s to %s' % (ctx.nstr(a), ctx.nstr(b)))
        if integral:
            s += integral
        else:
            integral, ierr = ctx.quad(f, interval, error=True)
            if verbose:
                print('Integration error:', ierr)
            s += integral
            err += ierr
    finally:
        ctx.prec = orig
    if error:
        return (s, err)
    else:
        return s


def adaptive_extrapolation(ctx, update, emfun, kwargs):
    option = kwargs.get
    if ctx._fixed_precision:
        tol = option('tol', ctx.eps * 2 ** 10)
    else:
        tol = option('tol', ctx.eps / 2 ** 10)
    verbose = option('verbose', False)
    maxterms = option('maxterms', ctx.dps * 10)
    method = set(option('method', 'r+s').split('+'))
    skip = option('skip', 0)
    steps = iter(option('steps', xrange(10, 10 ** 9, 10)))
    strict = option('strict')
    summer = []
    if 'd' in method or 'direct' in method:
        TRY_RICHARDSON = TRY_SHANKS = TRY_EULER_MACLAURIN = False
    else:
        TRY_RICHARDSON = 'r' in method or 'richardson' in method
        TRY_SHANKS = 's' in method or 'shanks' in method
        TRY_EULER_MACLAURIN = 'e' in method or 'euler-maclaurin' in method

        def init_levin(m):
            variant = kwargs.get('levin_variant', 'u')
            if isinstance(variant, str):
                if variant == 'all':
                    variant = ['u', 'v', 't']
                else:
                    variant = [variant]
            for s in variant:
                L = levin_class(method=m, variant=s)
                L.ctx = ctx
                L.name = m + '(' + s + ')'
                summer.append(L)
        if 'l' in method or 'levin' in method:
            init_levin('levin')
        if 'sidi' in method:
            init_levin('sidi')
        if 'a' in method or 'alternating' in method:
            L = cohen_alt_class()
            L.ctx = ctx
            L.name = 'alternating'
            summer.append(L)
    last_richardson_value = 0
    shanks_table = []
    index = 0
    step = 10
    partial = []
    best = ctx.zero
    orig = ctx.prec
    try:
        if 'workprec' in kwargs:
            ctx.prec = kwargs['workprec']
        elif TRY_RICHARDSON or TRY_SHANKS or len(summer) != 0:
            ctx.prec = (ctx.prec + 10) * 4
        else:
            ctx.prec += 30
        while 1:
            if index >= maxterms:
                break
            try:
                step = next(steps)
            except StopIteration:
                pass
            if verbose:
                print('-' * 70)
                print('Adding terms #%i-#%i' % (index, index + step))
            update(partial, xrange(index, index + step))
            index += step
            best = partial[-1]
            error = abs(best - partial[-2])
            if verbose:
                print('Direct error: %s' % ctx.nstr(error))
            if error <= tol:
                return best
            if TRY_RICHARDSON:
                value, maxc = ctx.richardson(partial)
                richardson_error = abs(value - last_richardson_value)
                if verbose:
                    print('Richardson error: %s' % ctx.nstr(richardson_error))
                if richardson_error <= tol:
                    return value
                last_richardson_value = value
                if ctx.eps * maxc > tol:
                    if verbose:
                        print('Ran out of precision for Richardson')
                    TRY_RICHARDSON = False
                if richardson_error < error:
                    error = richardson_error
                    best = value
            if TRY_SHANKS:
                shanks_table = ctx.shanks(partial, shanks_table, randomized=True)
                row = shanks_table[-1]
                if len(row) == 2:
                    est1 = row[-1]
                    shanks_error = 0
                else:
                    est1, maxc, est2 = (row[-1], abs(row[-2]), row[-3])
                    shanks_error = abs(est1 - est2)
                if verbose:
                    print('Shanks error: %s' % ctx.nstr(shanks_error))
                if shanks_error <= tol:
                    return est1
                if ctx.eps * maxc > tol:
                    if verbose:
                        print('Ran out of precision for Shanks')
                    TRY_SHANKS = False
                if shanks_error < error:
                    error = shanks_error
                    best = est1
            for L in summer:
                est, lerror = L.update_psum(partial)
                if verbose:
                    print('%s error: %s' % (L.name, ctx.nstr(lerror)))
                if lerror <= tol:
                    return est
                if lerror < error:
                    error = lerror
                    best = est
            if TRY_EULER_MACLAURIN:
                if ctx.almosteq(ctx.mpc(ctx.sign(partial[-1]) / ctx.sign(partial[-2])), -1):
                    if verbose:
                        print('NOT using Euler-Maclaurin: the series appears to be alternating, so numerical\n quadrature will most likely fail')
                    TRY_EULER_MACLAURIN = False
                else:
                    value, em_error = emfun(index, tol)
                    value += partial[-1]
                    if verbose:
                        print('Euler-Maclaurin error: %s' % ctx.nstr(em_error))
                    if em_error <= tol:
                        return value
                    if em_error < error:
                        best = value
    finally:
        ctx.prec = orig
    if strict:
        raise ctx.NoConvergence
    if verbose:
        print('Warning: failed to converge to target accuracy')
    return best


def nsum(ctx, f, *intervals, **options):
    infinite, g = standardize(ctx, f, intervals, options)
    if not infinite:
        return +g()

    def update(partial_sums, indices):
        if partial_sums:
            psum = partial_sums[-1]
        else:
            psum = ctx.zero
        for k in indices:
            psum = psum + g(ctx.mpf(k))
            partial_sums.append(psum)
    prec = ctx.prec

    def emfun(point, tol):
        workprec = ctx.prec
        ctx.prec = prec + 10
        v = ctx.sumem(g, [point, ctx.inf], tol, error=1)
        ctx.prec = workprec
        return v
    return +ctx.adaptive_extrapolation(update, emfun, options)


def wrapsafe(f):

    def g(*args):
        try:
            return f(*args)
        except (ArithmeticError, ValueError):
            return 0
    return g


def standardize(ctx, f, intervals, options):
    if options.get('ignore'):
        f = wrapsafe(f)
    finite = []
    infinite = []
    for k, points in enumerate(intervals):
        a, b = ctx._as_points(points)
        if b < a:
            return (False, lambda: ctx.zero)
        if a == ctx.ninf or b == ctx.inf:
            infinite.append((k, (a, b)))
        else:
            finite.append((k, (int(a), int(b))))
    if finite:
        f = fold_finite(ctx, f, finite)
        if not infinite:
            return (False, lambda: f(*[0] * len(intervals)))
    if infinite:
        f = standardize_infinite(ctx, f, infinite)
        f = fold_infinite(ctx, f, infinite)
        args = [0] * len(intervals)
        d = infinite[0][0]

        def g(k):
            args[d] = k
            return f(*args)
        return (True, g)


def cartesian_product(args):
    pools = map(tuple, args)
    result = [[]]
    for pool in pools:
        result = [x + [y] for x in result for y in pool]
    for prod in result:
        yield tuple(prod)


def fold_finite(ctx, f, intervals):
    if not intervals:
        return f
    indices = [v[0] for v in intervals]
    points = [v[1] for v in intervals]
    ranges = [xrange(a, b + 1) for a, b in points]

    def g(*args):
        args = list(args)
        s = ctx.zero
        for xs in cartesian_product(ranges):
            for dim, x in zip(indices, xs):
                args[dim] = ctx.mpf(x)
            s += f(*args)
        return s
    return g


def standardize_infinite(ctx, f, intervals):
    if not intervals:
        return f
    dim, [a, b] = intervals[-1]
    if a == ctx.ninf:
        if b == ctx.inf:

            def g(*args):
                args = list(args)
                k = args[dim]
                if k:
                    s = f(*args)
                    args[dim] = -k
                    s += f(*args)
                    return s
                else:
                    return f(*args)
        else:

            def g(*args):
                args = list(args)
                args[dim] = b - args[dim]
                return f(*args)
    else:

        def g(*args):
            args = list(args)
            args[dim] += a
            return f(*args)
    return standardize_infinite(ctx, g, intervals[:-1])


def fold_infinite(ctx, f, intervals):
    if len(intervals) < 2:
        return f
    dim1 = intervals[-2][0]
    dim2 = intervals[-1][0]

    def g(*args):
        args = list(args)
        n = int(args[dim1])
        s = ctx.zero
        args[dim2] = ctx.mpf(n)
        for x in xrange(n + 1):
            args[dim1] = ctx.mpf(x)
            s += f(*args)
        args[dim1] = ctx.mpf(n)
        for y in xrange(n):
            args[dim2] = ctx.mpf(y)
            s += f(*args)
        return s
    return fold_infinite(ctx, g, intervals[:-1])


def nprod(ctx, f, interval, nsum=False, **kwargs):
    if nsum or 'e' in kwargs.get('method', ''):
        orig = ctx.prec
        try:
            ctx.prec += 10
            v = ctx.nsum(lambda n: ctx.ln(f(n)), interval, **kwargs)
        finally:
            ctx.prec = orig
        return +ctx.exp(v)
    a, b = ctx._as_points(interval)
    if a == ctx.ninf:
        if b == ctx.inf:
            return f(0) * ctx.nprod(lambda k: f(-k) * f(k), [1, ctx.inf], **kwargs)
        return ctx.nprod(f, [-b, ctx.inf], **kwargs)
    elif b != ctx.inf:
        return ctx.fprod((f(ctx.mpf(k)) for k in xrange(int(a), int(b) + 1)))
    a = int(a)

    def update(partial_products, indices):
        if partial_products:
            pprod = partial_products[-1]
        else:
            pprod = ctx.one
        for k in indices:
            pprod = pprod * f(a + ctx.mpf(k))
            partial_products.append(pprod)
    return +ctx.adaptive_extrapolation(update, None, kwargs)


def limit(ctx, f, x, direction=1, exp=False, **kwargs):
    if ctx.isinf(x):
        direction = ctx.sign(x)
        g = lambda k: f(ctx.mpf(k + 1) * direction)
    else:
        direction *= ctx.one
        g = lambda k: f(x + direction / (k + 1))
    if exp:
        h = g
        g = lambda k: h(2 ** k)

    def update(values, indices):
        for k in indices:
            values.append(g(k + 1))
    if not 'steps' in kwargs:
        kwargs['steps'] = [10]
    return +ctx.adaptive_extrapolation(update, None, kwargs)
