# Copied from mpmath 1.3.0 by oracle/gen_tables_mpmath.py. Do not edit.
# Copyright (c) 2005-2021 Fredrik Johansson and mpmath contributors;
# the licence is in licenses/MPMATH.
# From: calculus/quadrature
import math
_rules = {}


def rule_of(ctx, cls):
    if cls not in _rules:
        _rules[cls] = cls(ctx)
    return _rules[cls]
xrange = range


class QuadratureRule(object):

    def __init__(self, ctx):
        self.ctx = ctx
        self.standard_cache = {}
        self.transformed_cache = {}
        self.interval_count = {}

    def clear(self):
        self.standard_cache = {}
        self.transformed_cache = {}
        self.interval_count = {}

    def calc_nodes(self, degree, prec, verbose=False):
        raise NotImplementedError

    def get_nodes(self, a, b, degree, prec, verbose=False):
        key = (a, b, degree, prec)
        if key in self.transformed_cache:
            return self.transformed_cache[key]
        orig = self.ctx.prec
        try:
            self.ctx.prec = prec + 20
            if (degree, prec) in self.standard_cache:
                nodes = self.standard_cache[degree, prec]
            else:
                nodes = self.calc_nodes(degree, prec, verbose)
                self.standard_cache[degree, prec] = nodes
            nodes = self.transform_nodes(nodes, a, b, verbose)
            if key in self.interval_count:
                self.transformed_cache[key] = nodes
            else:
                self.interval_count[key] = True
        finally:
            self.ctx.prec = orig
        return nodes

    def transform_nodes(self, nodes, a, b, verbose=False):
        ctx = self.ctx
        a = ctx.convert(a)
        b = ctx.convert(b)
        one = ctx.one
        if (a, b) == (-one, one):
            return nodes
        half = ctx.mpf(0.5)
        new_nodes = []
        if ctx.isinf(a) or ctx.isinf(b):
            if (a, b) == (ctx.ninf, ctx.inf):
                p05 = -half
                for x, w in nodes:
                    x2 = x * x
                    px1 = one - x2
                    spx1 = px1 ** p05
                    x = x * spx1
                    w *= spx1 / px1
                    new_nodes.append((x, w))
            elif a == ctx.ninf:
                b1 = b + 1
                for x, w in nodes:
                    u = 2 / (x + one)
                    x = b1 - u
                    w *= half * u ** 2
                    new_nodes.append((x, w))
            elif b == ctx.inf:
                a1 = a - 1
                for x, w in nodes:
                    u = 2 / (x + one)
                    x = a1 + u
                    w *= half * u ** 2
                    new_nodes.append((x, w))
            elif a == ctx.inf or b == ctx.ninf:
                return [(x, -w) for x, w in self.transform_nodes(nodes, b, a, verbose)]
            else:
                raise NotImplementedError
        else:
            C = (b - a) / 2
            D = (b + a) / 2
            for x, w in nodes:
                new_nodes.append((D + C * x, C * w))
        return new_nodes

    def guess_degree(self, prec):
        g = int(4 + max(0, self.ctx.log(prec / 30.0, 2)))
        g += 2
        return g

    def estimate_error(self, results, prec, epsilon):
        if len(results) == 2:
            return abs(results[0] - results[1])
        try:
            if results[-1] == results[-2] == results[-3]:
                return self.ctx.zero
            D1 = self.ctx.log(abs(results[-1] - results[-2]), 10)
            D2 = self.ctx.log(abs(results[-1] - results[-3]), 10)
        except ValueError:
            return epsilon
        D3 = -prec
        D4 = min(0, max(D1 ** 2 / D2, 2 * D1, D3))
        return self.ctx.mpf(10) ** int(D4)

    def summation(self, f, points, prec, epsilon, max_degree, verbose=False):
        ctx = self.ctx
        I = total_err = ctx.zero
        for i in xrange(len(points) - 1):
            a, b = (points[i], points[i + 1])
            if a == b:
                continue
            if (a, b) == (ctx.ninf, ctx.inf):
                _f = f
                f = lambda x: _f(-x) + _f(x)
                a, b = (ctx.zero, ctx.inf)
            results = []
            err = ctx.zero
            for degree in xrange(1, max_degree + 1):
                nodes = self.get_nodes(a, b, degree, prec, verbose)
                if verbose:
                    print('Integrating from %s to %s (degree %s of %s)' % (ctx.nstr(a), ctx.nstr(b), degree, max_degree))
                result = self.sum_next(f, nodes, degree, prec, results, verbose)
                results.append(result)
                if degree > 1:
                    err = self.estimate_error(results, prec, epsilon)
                    if verbose:
                        print('Estimated error:', ctx.nstr(err), ' epsilon:', ctx.nstr(epsilon), ' result: ', ctx.nstr(result))
                    if err <= epsilon:
                        break
            I += results[-1]
            total_err += err
        if total_err > epsilon:
            if verbose:
                print('Failed to reach full accuracy. Estimated error:', ctx.nstr(total_err))
        return (I, total_err)

    def sum_next(self, f, nodes, degree, prec, previous, verbose=False):
        return self.ctx.fdot(((w, f(x)) for x, w in nodes))


class TanhSinh(QuadratureRule):

    def sum_next(self, f, nodes, degree, prec, previous, verbose=False):
        h = self.ctx.mpf(2) ** (-degree)
        if previous:
            S = previous[-1] / (h * 2)
        else:
            S = self.ctx.zero
        S += self.ctx.fdot(((w, f(x)) for x, w in nodes))
        return h * S

    def calc_nodes(self, degree, prec, verbose=False):
        ctx = self.ctx
        nodes = []
        extra = 20
        ctx.prec += extra
        tol = ctx.ldexp(1, -prec - 10)
        pi4 = ctx.pi / 4
        t0 = ctx.ldexp(1, -degree)
        if degree == 1:
            nodes.append((ctx.zero, ctx.pi / 2))
            h = t0
        else:
            h = t0 * 2
        expt0 = ctx.exp(t0)
        a = pi4 * expt0
        b = pi4 / expt0
        udelta = ctx.exp(h)
        urdelta = 1 / udelta
        for k in xrange(0, 20 * 2 ** degree + 1):
            c = ctx.exp(a - b)
            d = 1 / c
            co = (c + d) / 2
            si = (c - d) / 2
            x = si / co
            w = (a + b) / co ** 2
            diff = abs(x - 1)
            if diff <= tol:
                break
            nodes.append((x, w))
            nodes.append((-x, w))
            a *= udelta
            b *= urdelta
            if verbose and k % 300 == 150:
                print('Calculating nodes:', ctx.nstr(-ctx.log(diff, 10) / prec))
        ctx.prec -= extra
        return nodes


class GaussLegendre(QuadratureRule):

    def calc_nodes(self, degree, prec, verbose=False):
        ctx = self.ctx
        epsilon = ctx.ldexp(1, -prec - 8)
        orig = ctx.prec
        ctx.prec = int(prec * 1.5)
        if degree == 1:
            x = ctx.sqrt(ctx.mpf(3) / 5)
            w = ctx.mpf(5) / 9
            nodes = [(-x, w), (ctx.zero, ctx.mpf(8) / 9), (x, w)]
            ctx.prec = orig
            return nodes
        nodes = []
        n = 3 * 2 ** (degree - 1)
        upto = n // 2 + 1
        for j in xrange(1, upto):
            r = ctx.mpf(math.cos(math.pi * (j - 0.25) / (n + 0.5)))
            while 1:
                t1, t2 = (1, 0)
                for j1 in xrange(1, n + 1):
                    t3, t2, t1 = (t2, t1, ((2 * j1 - 1) * r * t1 - (j1 - 1) * t2) / j1)
                t4 = n * (r * t1 - t2) / (r ** 2 - 1)
                a = t1 / t4
                r = r - a
                if abs(a) < epsilon:
                    break
            x = r
            w = 2 / ((1 - r ** 2) * t4 ** 2)
            if verbose and j % 30 == 15:
                print('Computing nodes (%i of %i)' % (j, upto))
            nodes.append((x, w))
            nodes.append((-x, w))
        ctx.prec = orig
        return nodes


def quad(ctx, f, *points, **kwargs):
    rule = kwargs.get('method', 'tanh-sinh')
    if type(rule) is str:
        if rule == 'tanh-sinh':
            rule = rule_of(ctx, TanhSinh)
        elif rule == 'gauss-legendre':
            rule = rule_of(ctx, GaussLegendre)
        else:
            raise ValueError('unknown quadrature rule: %s' % rule)
    else:
        rule = rule(ctx)
    verbose = kwargs.get('verbose')
    dim = len(points)
    orig = prec = ctx.prec
    epsilon = ctx.eps / 8
    m = kwargs.get('maxdegree') or rule.guess_degree(prec)
    points = [ctx._as_points(p) for p in points]
    try:
        ctx.prec += 20
        if dim == 1:
            v, err = rule.summation(f, points[0], prec, epsilon, m, verbose)
        elif dim == 2:
            v, err = rule.summation(lambda x: rule.summation(lambda y: f(x, y), points[1], prec, epsilon, m)[0], points[0], prec, epsilon, m, verbose)
        elif dim == 3:
            v, err = rule.summation(lambda x: rule.summation(lambda y: rule.summation(lambda z: f(x, y, z), points[2], prec, epsilon, m)[0], points[1], prec, epsilon, m)[0], points[0], prec, epsilon, m, verbose)
        else:
            raise NotImplementedError('quadrature must have dim 1, 2 or 3')
    finally:
        ctx.prec = orig
    if kwargs.get('error'):
        return (+v, err)
    return +v


def quadts(ctx, *args, **kwargs):
    kwargs['method'] = 'tanh-sinh'
    return ctx.quad(*args, **kwargs)


def quadgl(ctx, *args, **kwargs):
    kwargs['method'] = 'gauss-legendre'
    return ctx.quad(*args, **kwargs)


def quadosc(ctx, f, interval, omega=None, period=None, zeros=None):
    a, b = ctx._as_points(interval)
    a = ctx.convert(a)
    b = ctx.convert(b)
    if [omega, period, zeros].count(None) != 2:
        raise ValueError('must specify exactly one of omega, period, zeros')
    if a == ctx.ninf and b == ctx.inf:
        s1 = ctx.quadosc(f, [a, 0], omega=omega, zeros=zeros, period=period)
        s2 = ctx.quadosc(f, [0, b], omega=omega, zeros=zeros, period=period)
        return s1 + s2
    if a == ctx.ninf:
        if zeros:
            return ctx.quadosc(lambda x: f(-x), [-b, -a], lambda n: zeros(-n))
        else:
            return ctx.quadosc(lambda x: f(-x), [-b, -a], omega=omega, period=period)
    if b != ctx.inf:
        raise ValueError('quadosc requires an infinite integration interval')
    if not zeros:
        if omega:
            period = 2 * ctx.pi / omega
        zeros = lambda n: n * period / 2
    n = 1
    s = ctx.quadgl(f, [a, zeros(n)])

    def term(k):
        return ctx.quadgl(f, [zeros(k), zeros(k + 1)])
    s += ctx.nsum(term, [n, ctx.inf])
    return s


def quadsubdiv(ctx, f, interval, tol=None, maxintervals=None, **kwargs):
    queue = []
    for i in range(len(interval) - 1):
        queue.append((interval[i], interval[i + 1]))
    total = ctx.zero
    total_error = ctx.zero
    if maxintervals is None:
        maxintervals = 10 * ctx.prec
    count = 0
    quad_args = kwargs.copy()
    quad_args['verbose'] = False
    quad_args['error'] = True
    if tol is None:
        tol = +ctx.eps
    orig = ctx.prec
    try:
        ctx.prec += 5
        while queue:
            a, b = queue.pop()
            s, err = ctx.quad(f, [a, b], **quad_args)
            if kwargs.get('verbose'):
                print('subinterval', count, a, b, err)
            if err < tol or count > maxintervals:
                total += s
                total_error += err
            else:
                count += 1
                if count == maxintervals and kwargs.get('verbose'):
                    print('warning: number of intervals exceeded maxintervals')
                if a == -ctx.inf and b == ctx.inf:
                    m = 0
                elif a == -ctx.inf:
                    m = min(b - 1, 2 * b)
                elif b == ctx.inf:
                    m = max(a + 1, 2 * a)
                else:
                    m = a + (b - a) / 2
                queue.append((a, m))
                queue.append((m, b))
    finally:
        ctx.prec = orig
    if kwargs.get('error'):
        return (+total, +total_error)
    else:
        return +total
