# Copied from mpmath 1.3.0 by oracle/gen_tables_mpmath.py. Do not edit.
# Copyright (c) 2005-2021 Fredrik Johansson and mpmath contributors;
# the licence is in licenses/MPMATH.
# From: identification
import re
from math import isqrt
def sqrt_fixed(x, prec):
    return isqrt(x << prec)
int_types = (int,)
xrange = range


def round_fixed(x, prec):
    return x + (1 << prec - 1) >> prec << prec


def pslq(ctx, x, tol=None, maxcoeff=1000, maxsteps=100, verbose=False):
    n = len(x)
    if n < 2:
        raise ValueError('n cannot be less than 2')
    prec = ctx.prec
    if prec < 53:
        raise ValueError('prec cannot be less than 53')
    if verbose and prec // max(2, n) < 5:
        print('Warning: precision for PSLQ may be too low')
    target = int(prec * 0.75)
    if tol is None:
        tol = ctx.mpf(2) ** (-target)
    else:
        tol = ctx.convert(tol)
    extra = 60
    prec += extra
    if verbose:
        print('PSLQ using prec %i and tol %s' % (prec, ctx.nstr(tol)))
    tol = ctx.to_fixed(tol, prec)
    assert tol
    x = [None] + [ctx.to_fixed(ctx.mpf(xk), prec) for xk in x]
    minx = min((abs(xx) for xx in x[1:]))
    if not minx:
        raise ValueError('PSLQ requires a vector of nonzero numbers')
    if minx < tol // 100:
        if verbose:
            print('STOPPING: (one number is too small)')
        return None
    g = sqrt_fixed((4 << prec) // 3, prec)
    A = {}
    B = {}
    H = {}
    for i in xrange(1, n + 1):
        for j in xrange(1, n + 1):
            A[i, j] = B[i, j] = (i == j) << prec
            H[i, j] = 0
    s = [None] + [0] * n
    for k in xrange(1, n + 1):
        t = 0
        for j in xrange(k, n + 1):
            t += x[j] ** 2 >> prec
        s[k] = sqrt_fixed(t, prec)
    t = s[1]
    y = x[:]
    for k in xrange(1, n + 1):
        y[k] = (x[k] << prec) // t
        s[k] = (s[k] << prec) // t
    for i in xrange(1, n + 1):
        for j in xrange(i + 1, n):
            H[i, j] = 0
        if i <= n - 1:
            if s[i]:
                H[i, i] = (s[i + 1] << prec) // s[i]
            else:
                H[i, i] = 0
        for j in range(1, i):
            sjj1 = s[j] * s[j + 1]
            if sjj1:
                H[i, j] = (-y[i] * y[j] << prec) // sjj1
            else:
                H[i, j] = 0
    for i in xrange(2, n + 1):
        for j in xrange(i - 1, 0, -1):
            if H[j, j]:
                t = round_fixed((H[i, j] << prec) // H[j, j], prec)
            else:
                continue
            y[j] = y[j] + (t * y[i] >> prec)
            for k in xrange(1, j + 1):
                H[i, k] = H[i, k] - (t * H[j, k] >> prec)
            for k in xrange(1, n + 1):
                A[i, k] = A[i, k] - (t * A[j, k] >> prec)
                B[k, j] = B[k, j] + (t * B[k, i] >> prec)
    for REP in range(maxsteps):
        m = -1
        szmax = -1
        for i in range(1, n):
            h = H[i, i]
            sz = g ** i * abs(h) >> prec * (i - 1)
            if sz > szmax:
                m = i
                szmax = sz
        y[m], y[m + 1] = (y[m + 1], y[m])
        for i in xrange(1, n + 1):
            H[m, i], H[m + 1, i] = (H[m + 1, i], H[m, i])
        for i in xrange(1, n + 1):
            A[m, i], A[m + 1, i] = (A[m + 1, i], A[m, i])
        for i in xrange(1, n + 1):
            B[i, m], B[i, m + 1] = (B[i, m + 1], B[i, m])
        if m <= n - 2:
            t0 = sqrt_fixed(H[m, m] ** 2 + H[m, m + 1] ** 2 >> prec, prec)
            if not t0:
                break
            t1 = (H[m, m] << prec) // t0
            t2 = (H[m, m + 1] << prec) // t0
            for i in xrange(m, n + 1):
                t3 = H[i, m]
                t4 = H[i, m + 1]
                H[i, m] = t1 * t3 + t2 * t4 >> prec
                H[i, m + 1] = -t2 * t3 + t1 * t4 >> prec
        for i in xrange(m + 1, n + 1):
            for j in xrange(min(i - 1, m + 1), 0, -1):
                try:
                    t = round_fixed((H[i, j] << prec) // H[j, j], prec)
                except ZeroDivisionError:
                    break
                y[j] = y[j] + (t * y[i] >> prec)
                for k in xrange(1, j + 1):
                    H[i, k] = H[i, k] - (t * H[j, k] >> prec)
                for k in xrange(1, n + 1):
                    A[i, k] = A[i, k] - (t * A[j, k] >> prec)
                    B[k, j] = B[k, j] + (t * B[k, i] >> prec)
        best_err = maxcoeff << prec
        for i in xrange(1, n + 1):
            err = abs(y[i])
            if err < tol:
                vec = [int(round_fixed(B[j, i], prec) >> prec) for j in range(1, n + 1)]
                if max((abs(v) for v in vec)) < maxcoeff:
                    if verbose:
                        print('FOUND relation at iter %i/%i, error: %s' % (REP, maxsteps, ctx.nstr(err / ctx.mpf(2) ** prec, 1)))
                    return vec
            best_err = min(err, best_err)
        recnorm = max((abs(h) for h in H.values()))
        if recnorm:
            norm = (1 << 2 * prec) // recnorm >> prec
            norm //= 100
        else:
            norm = ctx.inf
        if verbose:
            print('%i/%i:  Error: %8s   Norm: %s' % (REP, maxsteps, ctx.nstr(best_err / ctx.mpf(2) ** prec, 1), norm))
        if norm >= maxcoeff:
            break
    if verbose:
        print('CANCELLING after step %i/%i.' % (REP, maxsteps))
        print('Could not find an integer relation. Norm bound: %s' % norm)
    return None


def findpoly(ctx, x, n=1, **kwargs):
    x = ctx.mpf(x)
    if n < 1:
        raise ValueError('n cannot be less than 1')
    if x == 0:
        return [1, 0]
    xs = [ctx.mpf(1)]
    for i in range(1, n + 1):
        xs.append(x ** i)
        a = ctx.pslq(xs, **kwargs)
        if a is not None:
            return a[::-1]


def fracgcd(p, q):
    x, y = (p, q)
    while y:
        x, y = (y, x % y)
    if x != 1:
        p //= x
        q //= x
    if q == 1:
        return p
    return (p, q)


def pslqstring(r, constants):
    q = r[0]
    r = r[1:]
    s = []
    for i in range(len(r)):
        p = r[i]
        if p:
            z = fracgcd(-p, q)
            cs = constants[i][1]
            if cs == '1':
                cs = ''
            else:
                cs = '*' + cs
            if isinstance(z, int_types):
                if z > 0:
                    term = str(z) + cs
                else:
                    term = '(%s)' % z + cs
            else:
                term = '(%s/%s)' % z + cs
            s.append(term)
    s = ' + '.join(s)
    if '+' in s or '*' in s:
        s = '(' + s + ')'
    return s or '0'


def prodstring(r, constants):
    q = r[0]
    r = r[1:]
    num = []
    den = []
    for i in range(len(r)):
        p = r[i]
        if p:
            z = fracgcd(-p, q)
            cs = constants[i][1]
            if isinstance(z, int_types):
                if abs(z) == 1:
                    t = cs
                else:
                    t = '%s**%s' % (cs, abs(z))
                [num, den][z < 0].append(t)
            else:
                t = '%s**(%s/%s)' % (cs, abs(z[0]), z[1])
                [num, den][z[0] < 0].append(t)
    num = '*'.join(num)
    den = '*'.join(den)
    if num and den:
        return '(%s)/(%s)' % (num, den)
    if num:
        return num
    if den:
        return '1/(%s)' % den


def quadraticstring(ctx, t, a, b, c):
    if c < 0:
        a, b, c = (-a, -b, -c)
    u1 = (-b + ctx.sqrt(b ** 2 - 4 * a * c)) / (2 * c)
    u2 = (-b - ctx.sqrt(b ** 2 - 4 * a * c)) / (2 * c)
    if abs(u1 - t) < abs(u2 - t):
        if b:
            s = '((%s+sqrt(%s))/%s)' % (-b, b ** 2 - 4 * a * c, 2 * c)
        else:
            s = '(sqrt(%s)/%s)' % (-4 * a * c, 2 * c)
    elif b:
        s = '((%s-sqrt(%s))/%s)' % (-b, b ** 2 - 4 * a * c, 2 * c)
    else:
        s = '(-sqrt(%s)/%s)' % (-4 * a * c, 2 * c)
    return s


transforms = [(lambda ctx, x, c: x * c, '$y/$c', 0), (lambda ctx, x, c: x / c, '$c*$y', 1), (lambda ctx, x, c: c / x, '$c/$y', 0), (lambda ctx, x, c: (x * c) ** 2, 'sqrt($y)/$c', 0), (lambda ctx, x, c: (x / c) ** 2, '$c*sqrt($y)', 1), (lambda ctx, x, c: (c / x) ** 2, '$c/sqrt($y)', 0), (lambda ctx, x, c: c * x ** 2, 'sqrt($y)/sqrt($c)', 1), (lambda ctx, x, c: x ** 2 / c, 'sqrt($c)*sqrt($y)', 1), (lambda ctx, x, c: c / x ** 2, 'sqrt($c)/sqrt($y)', 1), (lambda ctx, x, c: ctx.sqrt(x * c), '$y**2/$c', 0), (lambda ctx, x, c: ctx.sqrt(x / c), '$c*$y**2', 1), (lambda ctx, x, c: ctx.sqrt(c / x), '$c/$y**2', 0), (lambda ctx, x, c: c * ctx.sqrt(x), '$y**2/$c**2', 1), (lambda ctx, x, c: ctx.sqrt(x) / c, '$c**2*$y**2', 1), (lambda ctx, x, c: c / ctx.sqrt(x), '$c**2/$y**2', 1), (lambda ctx, x, c: ctx.exp(x * c), 'log($y)/$c', 0), (lambda ctx, x, c: ctx.exp(x / c), '$c*log($y)', 1), (lambda ctx, x, c: ctx.exp(c / x), '$c/log($y)', 0), (lambda ctx, x, c: c * ctx.exp(x), 'log($y/$c)', 1), (lambda ctx, x, c: ctx.exp(x) / c, 'log($c*$y)', 1), (lambda ctx, x, c: c / ctx.exp(x), 'log($c/$y)', 0), (lambda ctx, x, c: ctx.ln(x * c), 'exp($y)/$c', 0), (lambda ctx, x, c: ctx.ln(x / c), '$c*exp($y)', 1), (lambda ctx, x, c: ctx.ln(c / x), '$c/exp($y)', 0), (lambda ctx, x, c: c * ctx.ln(x), 'exp($y/$c)', 1), (lambda ctx, x, c: ctx.ln(x) / c, 'exp($c*$y)', 1), (lambda ctx, x, c: c / ctx.ln(x), 'exp($c/$y)', 0)]


def identify(ctx, x, constants=[], tol=None, maxcoeff=1000, full=False, verbose=False):
    solutions = []

    def addsolution(s):
        if verbose:
            print('Found: ', s)
        solutions.append(s)
    x = ctx.mpf(x)
    if x == 0:
        if full:
            return ['0']
        else:
            return '0'
    if x < 0:
        sol = ctx.identify(-x, constants, tol, maxcoeff, full, verbose)
        if sol is None:
            return sol
        if full:
            return ['-(%s)' % s for s in sol]
        else:
            return '-(%s)' % sol
    if tol:
        tol = ctx.mpf(tol)
    else:
        tol = ctx.eps ** 0.7
    M = maxcoeff
    if constants:
        if isinstance(constants, dict):
            constants = [(ctx.mpf(v), name) for name, v in sorted(constants.items())]
        else:
            namespace = {n: getattr(ctx, n) for p in constants for n in re.findall('[a-zA-Z_][a-zA-Z0-9_]*', p) if hasattr(ctx, n)}
            constants = [(eval(p, namespace), p) for p in constants]
    else:
        constants = []
    if 1 not in [value for name, value in constants]:
        constants = [(ctx.mpf(1), '1')] + constants
    for ft, ftn, red in transforms:
        for c, cn in constants:
            if red and cn == '1':
                continue
            t = ft(ctx, x, c)
            if abs(t) > M ** 2 or abs(t) < tol:
                continue
            r = ctx.pslq([t] + [a[0] for a in constants], tol, M)
            s = None
            if r is not None and max((abs(uw) for uw in r)) <= M and r[0]:
                s = pslqstring(r, constants)
            else:
                q = ctx.pslq([ctx.one, t, t ** 2], tol, M)
                if q is not None and len(q) == 3 and q[2]:
                    aa, bb, cc = q
                    if max(abs(aa), abs(bb), abs(cc)) <= M:
                        s = quadraticstring(ctx, t, aa, bb, cc)
            if s:
                if cn == '1' and '/$c' in ftn:
                    s = ftn.replace('$y', s).replace('/$c', '')
                else:
                    s = ftn.replace('$y', s).replace('$c', cn)
                addsolution(s)
                if not full:
                    return solutions[0]
            if verbose:
                print('.')
    if x != 1:
        ilogs = [2, 3, 5, 7]
        logs = []
        for a, s in constants:
            if not sum((bool(ctx.findpoly(ctx.ln(a) / ctx.ln(i), 1)) for i in ilogs)):
                logs.append((ctx.ln(a), s))
        logs = [(ctx.ln(i), str(i)) for i in ilogs] + logs
        r = ctx.pslq([ctx.ln(x)] + [a[0] for a in logs], tol, M)
        if r is not None and max((abs(uw) for uw in r)) <= M and r[0]:
            addsolution(prodstring(r, logs))
            if not full:
                return solutions[0]
    if full:
        return sorted(solutions, key=len)
    else:
        return None
