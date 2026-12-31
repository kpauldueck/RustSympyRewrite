# Copied from mpmath 1.3.0 by oracle/gen_tables_mpmath.py. Do not edit.
# Copyright (c) 2005-2021 Fredrik Johansson and mpmath contributors;
# the licence is in licenses/MPMATH.
# From: calculus/inverselaplace
_rules = {}


def rule_of(ctx, cls):
    if cls not in _rules:
        _rules[cls] = cls(ctx)
    return _rules[cls]


class InverseLaplaceTransform(object):

    def __init__(self, ctx):
        self.ctx = ctx

    def calc_laplace_parameter(self, t, **kwargs):
        raise NotImplementedError

    def calc_time_domain_solution(self, fp):
        raise NotImplementedError


class FixedTalbot(InverseLaplaceTransform):

    def calc_laplace_parameter(self, t, **kwargs):
        self.t = self.ctx.convert(t)
        self.tmax = self.ctx.convert(kwargs.get('tmax', self.t))
        if 'degree' in kwargs:
            self.degree = kwargs['degree']
            self.dps_goal = self.degree
        else:
            self.dps_goal = int(1.72 * self.ctx.dps)
            self.degree = max(12, int(1.38 * self.dps_goal))
        M = self.degree
        self.dps_orig = self.ctx.dps
        self.ctx.dps = self.dps_goal
        self.r = kwargs.get('r', self.ctx.fraction(2, 5) * M)
        self.theta = self.ctx.linspace(0.0, self.ctx.pi, M + 1)
        self.cot_theta = self.ctx.matrix(M, 1)
        self.cot_theta[0] = 0
        self.delta = self.ctx.matrix(M, 1)
        self.delta[0] = self.r
        for i in range(1, M):
            self.cot_theta[i] = self.ctx.cot(self.theta[i])
            self.delta[i] = self.r * self.theta[i] * (self.cot_theta[i] + 1j)
        self.p = self.ctx.matrix(M, 1)
        self.p = self.delta / self.tmax

    def calc_time_domain_solution(self, fp, t, manual_prec=False):
        self.t = self.ctx.convert(t)
        theta = self.theta
        delta = self.delta
        M = self.degree
        p = self.p
        r = self.r
        ans = self.ctx.matrix(M, 1)
        ans[0] = self.ctx.exp(delta[0]) * fp[0] / 2
        for i in range(1, M):
            ans[i] = self.ctx.exp(delta[i]) * fp[i] * (1 + 1j * theta[i] * (1 + self.cot_theta[i] ** 2) - 1j * self.cot_theta[i])
        result = self.ctx.fraction(2, 5) * self.ctx.fsum(ans) / self.t
        if not manual_prec:
            self.ctx.dps = self.dps_orig
        return result.real


class Stehfest(InverseLaplaceTransform):

    def calc_laplace_parameter(self, t, **kwargs):
        self.t = self.ctx.convert(t)
        if 'degree' in kwargs:
            self.degree = kwargs['degree']
            self.dps_goal = int(1.38 * self.degree)
        else:
            self.dps_goal = int(2.93 * self.ctx.dps)
            self.degree = max(16, self.dps_goal)
        if self.degree % 2 > 0:
            self.degree += 1
        M = self.degree
        self.dps_orig = self.ctx.dps
        self.ctx.dps = self.dps_goal
        self.V = self._coeff()
        self.p = self.ctx.matrix(self.ctx.arange(1, M + 1)) * self.ctx.ln2 / self.t

    def _coeff(self):
        M = self.degree
        M2 = int(M / 2)
        V = self.ctx.matrix(M, 1)
        for k in range(1, M + 1):
            z = self.ctx.matrix(min(k, M2) + 1, 1)
            for j in range(int((k + 1) / 2), min(k, M2) + 1):
                z[j] = self.ctx.power(j, M2) * self.ctx.fac(2 * j) / (self.ctx.fac(M2 - j) * self.ctx.fac(j) * self.ctx.fac(j - 1) * self.ctx.fac(k - j) * self.ctx.fac(2 * j - k))
            V[k - 1] = self.ctx.power(-1, k + M2) * self.ctx.fsum(z)
        return V

    def calc_time_domain_solution(self, fp, t, manual_prec=False):
        self.t = self.ctx.convert(t)
        result = self.ctx.fdot(self.V, fp) * self.ctx.ln2 / self.t
        if not manual_prec:
            self.ctx.dps = self.dps_orig
        return result.real


class deHoog(InverseLaplaceTransform):

    def calc_laplace_parameter(self, t, **kwargs):
        self.t = self.ctx.convert(t)
        self.tmax = kwargs.get('tmax', self.t)
        if 'degree' in kwargs:
            self.degree = kwargs['degree']
            self.dps_goal = int(1.38 * self.degree)
        else:
            self.dps_goal = int(self.ctx.dps * 1.36)
            self.degree = max(10, self.dps_goal)
        M = self.degree
        tmp = self.ctx.power(10.0, -self.dps_goal)
        self.alpha = self.ctx.convert(kwargs.get('alpha', tmp))
        self.tol = self.ctx.convert(kwargs.get('tol', self.alpha * 10.0))
        self.np = 2 * self.degree + 1
        self.dps_orig = self.ctx.dps
        self.ctx.dps = self.dps_goal
        self.scale = kwargs.get('scale', 2)
        self.T = self.ctx.convert(kwargs.get('T', self.scale * self.tmax))
        self.p = self.ctx.matrix(2 * M + 1, 1)
        self.gamma = self.alpha - self.ctx.log(self.tol) / (self.scale * self.T)
        self.p = self.gamma + self.ctx.pi * self.ctx.matrix(self.ctx.arange(self.np)) / self.T * 1j

    def calc_time_domain_solution(self, fp, t, manual_prec=False):
        M = self.degree
        np = self.np
        T = self.T
        self.t = self.ctx.convert(t)
        e = self.ctx.zeros(np, M + 1)
        q = self.ctx.matrix(2 * M, M)
        d = self.ctx.matrix(np, 1)
        A = self.ctx.zeros(np + 1, 1)
        B = self.ctx.ones(np + 1, 1)
        e[:, 0] = 0.0 + 0j
        q[0, 0] = fp[1] / (fp[0] / 2)
        for i in range(1, 2 * M):
            q[i, 0] = fp[i + 1] / fp[i]
        for r in range(1, M + 1):
            mr = 2 * (M - r) + 1
            e[0:mr, r] = q[1:mr + 1, r - 1] - q[0:mr, r - 1] + e[1:mr + 1, r - 1]
            if not r == M:
                rq = r + 1
                mr = 2 * (M - rq) + 1 + 2
                for i in range(mr):
                    q[i, rq - 1] = q[i + 1, rq - 2] * e[i + 1, rq - 1] / e[i, rq - 1]
        d[0] = fp[0] / 2
        for r in range(1, M + 1):
            d[2 * r - 1] = -q[0, r - 1]
            d[2 * r] = -e[0, r]
        A[0] = 0.0 + 0j
        A[1] = d[0]
        B[0:2] = 1.0 + 0j
        z = self.ctx.expjpi(self.t / T)
        for i in range(1, 2 * M):
            A[i + 1] = A[i] + d[i] * A[i - 1] * z
            B[i + 1] = B[i] + d[i] * B[i - 1] * z
        brem = (1 + (d[2 * M - 1] - d[2 * M]) * z) / 2
        rem = brem * self.ctx.powm1(1 + d[2 * M] * z / brem, self.ctx.fraction(1, 2))
        A[np] = A[2 * M] + rem * A[2 * M - 1]
        B[np] = B[2 * M] + rem * B[2 * M - 1]
        result = self.ctx.exp(self.gamma * self.t) / T * (A[np] / B[np]).real
        if not manual_prec:
            self.ctx.dps = self.dps_orig
        return result


class Cohen(InverseLaplaceTransform):

    def calc_laplace_parameter(self, t, **kwargs):
        self.t = self.ctx.convert(t)
        if 'degree' in kwargs:
            self.degree = kwargs['degree']
            self.dps_goal = int(1.5 * self.degree)
        else:
            self.dps_goal = int(self.ctx.dps * 1.74)
            self.degree = max(22, int(1.31 * self.dps_goal))
        M = self.degree + 1
        self.dps_orig = self.ctx.dps
        self.ctx.dps = self.dps_goal
        ttwo = 2 * self.t
        tmp = self.ctx.dps * self.ctx.log(10) + self.ctx.log(ttwo)
        tmp = self.ctx.fraction(2, 3) * tmp
        self.alpha = self.ctx.convert(kwargs.get('alpha', tmp))
        a_t = self.alpha / ttwo
        p_t = self.ctx.pi * 1j / self.t
        self.p = self.ctx.matrix(M, 1)
        self.p[0] = a_t
        for i in range(1, M):
            self.p[i] = a_t + i * p_t

    def calc_time_domain_solution(self, fp, t, manual_prec=False):
        self.t = self.ctx.convert(t)
        n = self.degree
        M = n + 1
        A = self.ctx.matrix(M, 1)
        for i in range(M):
            A[i] = fp[i].real
        d = (3 + self.ctx.sqrt(8)) ** n
        d = (d + 1 / d) / 2
        b = -self.ctx.one
        c = -d
        s = 0
        for k in range(n):
            c = b - c
            s = s + c * A[k + 1]
            b = 2 * (k + n) * (k - n) * b / ((2 * k + 1) * (k + self.ctx.one))
        result = self.ctx.exp(self.alpha / 2) / self.t * (A[0] / 2 - s / d)
        if not manual_prec:
            self.ctx.dps = self.dps_orig
        return result


def invertlaplace(ctx, f, t, **kwargs):
    rule = kwargs.get('method', 'cohen')
    if type(rule) is str:
        lrule = rule.lower()
        if lrule == 'talbot':
            rule = rule_of(ctx, FixedTalbot)
        elif lrule == 'stehfest':
            rule = rule_of(ctx, Stehfest)
        elif lrule == 'dehoog':
            rule = rule_of(ctx, deHoog)
        elif rule == 'cohen':
            rule = rule_of(ctx, Cohen)
        else:
            raise ValueError('unknown invlap algorithm: %s' % rule)
    else:
        rule = rule(ctx)
    rule.calc_laplace_parameter(t, **kwargs)
    fp = [f(p) for p in rule.p]
    return rule.calc_time_domain_solution(fp, t)


def invlaptalbot(ctx, *args, **kwargs):
    kwargs['method'] = 'talbot'
    return ctx.invertlaplace(*args, **kwargs)


def invlapstehfest(ctx, *args, **kwargs):
    kwargs['method'] = 'stehfest'
    return ctx.invertlaplace(*args, **kwargs)


def invlapdehoog(ctx, *args, **kwargs):
    kwargs['method'] = 'dehoog'
    return ctx.invertlaplace(*args, **kwargs)


def invlapcohen(ctx, *args, **kwargs):
    kwargs['method'] = 'cohen'
    return ctx.invertlaplace(*args, **kwargs)
