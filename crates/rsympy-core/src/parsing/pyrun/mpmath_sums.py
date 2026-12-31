# mpmath's `nsum` (calculus/extrapolation.py of mpmath 1.3.0; its licence is in
# licenses/MPMATH), as `core/mpctx.rs` runs it. Left out: Levin's method and
# the ones like it, Euler-Maclaurin, and what `verbose` prints.
from itertools import product as cartesian_product
from math import factorial
from mpmath import mp



def richardson(ctx, seq):
    if len(seq) < 3:
        raise ValueError('seq should be of minimum length 3')
    if ctx.sign(seq[-1] - seq[-2]) != ctx.sign(seq[-2] - seq[-3]):
        seq = seq[::2]
    N = len(seq) // 2 - 1
    s = ctx.zero
    c = (-1) ** N * N ** N / ctx.mpf(factorial(N))
    maxc = 1
    for k in range(N + 1):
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
    for i in range(START, STOP):
        row = []
        for j in range(i + 1):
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


def adaptive_extrapolation(ctx, update, emfun, kwargs):
    option = kwargs.get
    if ctx._fixed_precision:
        tol = option('tol', ctx.eps * 2 ** 10)
    else:
        tol = option('tol', ctx.eps / 2 ** 10)
    maxterms = option('maxterms', ctx.dps * 10)
    method = set(option('method', 'r+s').split('+'))
    skip = option('skip', 0)
    steps = iter(option('steps', range(10, 10 ** 9, 10)))
    strict = option('strict')
    if 'd' in method or 'direct' in method:
        TRY_RICHARDSON = TRY_SHANKS = False
    else:
        TRY_RICHARDSON = 'r' in method or 'richardson' in method
        TRY_SHANKS = 's' in method or 'shanks' in method
        TRY_EULER_MACLAURIN = 'e' in method or 'euler-maclaurin' in method

        if TRY_EULER_MACLAURIN or method & {'l', 'levin', 'sidi', 'a', 'alternating'}:
            mp.nsum_with_this_method()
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
        elif TRY_RICHARDSON or TRY_SHANKS:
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
            update(partial, range(index, index + step))
            index += step
            best = partial[-1]
            error = abs(best - partial[-2])
            if error <= tol:
                return best
            if TRY_RICHARDSON:
                value, maxc = richardson(ctx, partial)
                richardson_error = abs(value - last_richardson_value)
                if richardson_error <= tol:
                    return value
                last_richardson_value = value
                if ctx.eps * maxc > tol:
                    TRY_RICHARDSON = False
                if richardson_error < error:
                    error = richardson_error
                    best = value
            if TRY_SHANKS:
                shanks_table = shanks(ctx, partial, shanks_table, randomized=True)
                row = shanks_table[-1]
                if len(row) == 2:
                    est1 = row[-1]
                    shanks_error = 0
                else:
                    est1, maxc, est2 = (row[-1], abs(row[-2]), row[-3])
                    shanks_error = abs(est1 - est2)
                if shanks_error <= tol:
                    return est1
                if ctx.eps * maxc > tol:
                    TRY_SHANKS = False
                if shanks_error < error:
                    error = shanks_error
                    best = est1
    finally:
        ctx.prec = orig
    if strict:
        raise ctx.NoConvergence
    return best


def standardize(ctx, f, intervals, options):
    if options.get('ignore'):
        mp.nsum_with_ignore()
    finite = []
    infinite = []
    for k, points in enumerate(intervals):
        a, b = points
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


def fold_finite(ctx, f, intervals):
    if not intervals:
        return f
    indices = [v[0] for v in intervals]
    points = [v[1] for v in intervals]
    ranges = [range(a, b + 1) for a, b in points]

    def g(*args):
        args = list(args)
        s = ctx.zero
        for xs in cartesian_product(*ranges):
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
        for x in range(n + 1):
            args[dim1] = ctx.mpf(x)
            s += f(*args)
        args[dim1] = ctx.mpf(n)
        for y in range(n):
            args[dim2] = ctx.mpf(y)
            s += f(*args)
        return s
    return fold_infinite(ctx, g, intervals[:-1])


def nsum(f, *intervals, **options):
    ctx = mp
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
    return +adaptive_extrapolation(ctx, update, None, options)
