# Copied from SciPy 1.18.1 by oracle/gen_tables_scipy_sources.py. Do not edit.
# Copyright (c) 2001-2002 Enthought, Inc. 2003, SciPy Developers; the licence
# is in crates/rsympy-scipy/LICENSE-SCIPY.
# From: optimize/_zeros_py
import numpy as np
from collections import namedtuple
import operator
import warnings
from scipy._copied.shared import _zeros
from scipy._copied.result import OptimizeResult


_iter = 100


_xtol = 2e-12


_rtol = 4 * np.finfo(float).eps


_ECONVERGED = 0


_ESIGNERR = -1


_ECONVERR = -2


_EVALUEERR = -3


_ECALLBACK = -4


_EINPROGRESS = 1


CONVERGED = 'converged'


SIGNERR = 'sign error'


CONVERR = 'convergence error'


VALUEERR = 'value error'


INPROGRESS = 'No error'


flag_map = {_ECONVERGED: CONVERGED, _ESIGNERR: SIGNERR, _ECONVERR: CONVERR, _EVALUEERR: VALUEERR, _EINPROGRESS: INPROGRESS}


class RootResults(OptimizeResult):

    def __init__(self, root, iterations, function_calls, flag, method):
        self.root = root
        self.iterations = iterations
        self.function_calls = function_calls
        self.converged = flag == _ECONVERGED
        if flag in flag_map:
            self.flag = flag_map[flag]
        else:
            self.flag = flag
        self.method = method


def results_c(full_output, r, method):
    if full_output:
        x, funcalls, iterations, flag = r
        results = RootResults(root=x, iterations=iterations, function_calls=funcalls, flag=flag, method=method)
        return (x, results)
    else:
        return r


def _results_select(full_output, r, method):
    x, funcalls, iterations, flag = r
    if full_output:
        results = RootResults(root=x, iterations=iterations, function_calls=funcalls, flag=flag, method=method)
        return (x, results)
    return x


def _wrap_nan_raise(f):

    def f_raise(x, *args):
        fx = f(x, *args)
        f_raise._function_calls += 1
        if np.isnan(fx):
            msg = f'The function value at x={x} is NaN; solver cannot continue.'
            err = ValueError(msg)
            err._x = x
            err._function_calls = f_raise._function_calls
            raise err
        return fx
    f_raise._function_calls = 0
    return f_raise


def newton(func, x0, fprime=None, args=(), tol=1.48e-08, maxiter=50, fprime2=None, x1=None, rtol=0.0, full_output=False, disp=True):
    if tol <= 0:
        raise ValueError(f'tol too small ({tol:g} <= 0)')
    maxiter = operator.index(maxiter)
    if maxiter < 1:
        raise ValueError('maxiter must be greater than 0')
    if np.size(x0) > 1:
        return _array_newton(func, x0, fprime, args, tol, maxiter, fprime2, full_output)
    x0 = np.asarray(x0)[()] * 1.0
    p0 = x0
    funcalls = 0
    if fprime is not None:
        method = 'newton'
        for itr in range(maxiter):
            fval = func(p0, *args)
            funcalls += 1
            if fval == 0:
                return _results_select(full_output, (p0, funcalls, itr, _ECONVERGED), method)
            fder = fprime(p0, *args)
            funcalls += 1
            if fder == 0:
                msg = 'Derivative was zero.'
                if disp:
                    msg += f' Failed to converge after {itr + 1} iterations, value is {p0}.'
                    raise RuntimeError(msg)
                warnings.warn(msg, RuntimeWarning, stacklevel=2)
                return _results_select(full_output, (p0, funcalls, itr + 1, _ECONVERR), method)
            newton_step = fval / fder
            if fprime2:
                fder2 = fprime2(p0, *args)
                funcalls += 1
                method = 'halley'
                adj = newton_step * fder2 / fder / 2
                if np.abs(adj) < 1:
                    newton_step /= 1.0 - adj
            p = p0 - newton_step
            if np.isclose(p, p0, rtol=rtol, atol=tol):
                return _results_select(full_output, (p, funcalls, itr + 1, _ECONVERGED), method)
            p0 = p
    else:
        method = 'secant'
        if x1 is not None:
            if x1 == x0:
                raise ValueError('x1 and x0 must be different')
            p1 = x1
        else:
            eps = 0.0001
            p1 = x0 * (1 + eps)
            p1 += eps if p1 >= 0 else -eps
        q0 = func(p0, *args)
        funcalls += 1
        q1 = func(p1, *args)
        funcalls += 1
        if abs(q1) < abs(q0):
            p0, p1, q0, q1 = (p1, p0, q1, q0)
        for itr in range(maxiter):
            if q1 == q0:
                if p1 != p0:
                    msg = f'Tolerance of {p1 - p0} reached.'
                    if disp:
                        msg += f' Failed to converge after {itr + 1} iterations, value is {p1}.'
                        raise RuntimeError(msg)
                    warnings.warn(msg, RuntimeWarning, stacklevel=2)
                p = (p1 + p0) / 2.0
                return _results_select(full_output, (p, funcalls, itr + 1, _ECONVERR), method)
            elif abs(q1) > abs(q0):
                p = (-q0 / q1 * p1 + p0) / (1 - q0 / q1)
            else:
                p = (-q1 / q0 * p0 + p1) / (1 - q1 / q0)
            if np.isclose(p, p1, rtol=rtol, atol=tol):
                return _results_select(full_output, (p, funcalls, itr + 1, _ECONVERGED), method)
            p0, q0 = (p1, q1)
            p1 = p
            q1 = func(p1, *args)
            funcalls += 1
    if disp:
        msg = f'Failed to converge after {itr + 1} iterations, value is {p}.'
        raise RuntimeError(msg)
    return _results_select(full_output, (p, funcalls, itr + 1, _ECONVERR), method)


def _array_newton(func, x0, fprime, args, tol, maxiter, fprime2, full_output):
    p = np.array(x0, copy=True)
    failures = np.ones_like(p, dtype=bool)
    nz_der = np.ones_like(failures)
    if fprime is not None:
        for iteration in range(maxiter):
            fval = np.asarray(func(p, *args))
            if not fval.any():
                failures = fval.astype(bool)
                break
            fder = np.asarray(fprime(p, *args))
            nz_der = fder != 0
            if not nz_der.any():
                break
            dp = fval[nz_der] / fder[nz_der]
            if fprime2 is not None:
                fder2 = np.asarray(fprime2(p, *args))
                dp = dp / (1.0 - 0.5 * dp * fder2[nz_der] / fder[nz_der])
            p = np.asarray(p, dtype=np.result_type(p, dp, np.float64))
            p[nz_der] -= dp
            failures[nz_der] = np.abs(dp) >= tol
            if not failures[nz_der].any():
                break
    else:
        dx = np.finfo(float).eps ** 0.33
        p1 = p * (1 + dx) + np.where(p >= 0, dx, -dx)
        q0 = np.asarray(func(p, *args))
        q1 = np.asarray(func(p1, *args))
        active = np.ones_like(p, dtype=bool)
        for iteration in range(maxiter):
            nz_der = q1 != q0
            if not nz_der.any():
                p = (p1 + p) / 2.0
                break
            dp = (q1 * (p1 - p))[nz_der] / (q1 - q0)[nz_der]
            p = np.asarray(p, dtype=np.result_type(p, p1, dp, np.float64))
            p[nz_der] = p1[nz_der] - dp
            active_zero_der = ~nz_der & active
            p[active_zero_der] = (p1 + p)[active_zero_der] / 2.0
            active &= nz_der
            failures[nz_der] = np.abs(dp) >= tol
            if not failures[nz_der].any():
                break
            p1, p = (p, p1)
            q0 = q1
            q1 = np.asarray(func(p1, *args))
    zero_der = ~nz_der & failures
    if zero_der.any():
        if fprime is None:
            nonzero_dp = p1 != p
            zero_der_nz_dp = zero_der & nonzero_dp
            if zero_der_nz_dp.any():
                rms = np.sqrt(sum((p1[zero_der_nz_dp] - p[zero_der_nz_dp]) ** 2))
                warnings.warn(f'RMS of {rms:g} reached', RuntimeWarning, stacklevel=3)
        else:
            all_or_some = 'all' if zero_der.all() else 'some'
            msg = f'{all_or_some:s} derivatives were zero'
            warnings.warn(msg, RuntimeWarning, stacklevel=3)
    elif failures.any():
        all_or_some = 'all' if failures.all() else 'some'
        msg = f'{all_or_some:s} failed to converge after {maxiter:d} iterations'
        if failures.all():
            raise RuntimeError(msg)
        warnings.warn(msg, RuntimeWarning, stacklevel=3)
    if full_output:
        result = namedtuple('result', ('root', 'converged', 'zero_der'))
        p = result(p, ~failures, zero_der)
    return p


def bisect(f, a, b, args=(), xtol=_xtol, rtol=_rtol, maxiter=_iter, full_output=False, disp=True):
    if not isinstance(args, tuple):
        args = (args,)
    maxiter = operator.index(maxiter)
    if xtol <= 0:
        raise ValueError(f'xtol too small ({xtol:g} <= 0)')
    if rtol < _rtol:
        raise ValueError(f'rtol too small ({rtol:g} < {_rtol:g})')
    f = _wrap_nan_raise(f)
    r = _zeros._bisect(f, a, b, xtol, rtol, maxiter, args, full_output, disp)
    return results_c(full_output, r, 'bisect')


def ridder(f, a, b, args=(), xtol=_xtol, rtol=_rtol, maxiter=_iter, full_output=False, disp=True):
    if not isinstance(args, tuple):
        args = (args,)
    maxiter = operator.index(maxiter)
    if xtol <= 0:
        raise ValueError(f'xtol too small ({xtol:g} <= 0)')
    if rtol < _rtol:
        raise ValueError(f'rtol too small ({rtol:g} < {_rtol:g})')
    f = _wrap_nan_raise(f)
    r = _zeros._ridder(f, a, b, xtol, rtol, maxiter, args, full_output, disp)
    return results_c(full_output, r, 'ridder')


def brentq(f, a, b, args=(), xtol=_xtol, rtol=_rtol, maxiter=_iter, full_output=False, disp=True):
    if not isinstance(args, tuple):
        args = (args,)
    maxiter = operator.index(maxiter)
    if xtol <= 0:
        raise ValueError(f'xtol too small ({xtol:g} <= 0)')
    if rtol < _rtol:
        raise ValueError(f'rtol too small ({rtol:g} < {_rtol:g})')
    f = _wrap_nan_raise(f)
    r = _zeros._brentq(f, a, b, xtol, rtol, maxiter, args, full_output, disp)
    return results_c(full_output, r, 'brentq')


def brenth(f, a, b, args=(), xtol=_xtol, rtol=_rtol, maxiter=_iter, full_output=False, disp=True):
    if not isinstance(args, tuple):
        args = (args,)
    maxiter = operator.index(maxiter)
    if xtol <= 0:
        raise ValueError(f'xtol too small ({xtol:g} <= 0)')
    if rtol < _rtol:
        raise ValueError(f'rtol too small ({rtol:g} < {_rtol:g})')
    f = _wrap_nan_raise(f)
    r = _zeros._brenth(f, a, b, xtol, rtol, maxiter, args, full_output, disp)
    return results_c(full_output, r, 'brenth')


def _notclose(fs, rtol=_rtol, atol=_xtol):
    notclosefvals = all(fs) and all(np.isfinite(fs)) and (not any((any(np.isclose(_f, fs[i + 1:], rtol=rtol, atol=atol)) for i, _f in enumerate(fs[:-1]))))
    return notclosefvals


def _secant(xvals, fvals):
    x0, x1 = xvals[:2]
    f0, f1 = fvals[:2]
    if f0 == f1:
        return np.nan
    if np.abs(f1) > np.abs(f0):
        x2 = (-f0 / f1 * x1 + x0) / (1 - f0 / f1)
    else:
        x2 = (-f1 / f0 * x0 + x1) / (1 - f1 / f0)
    return x2


def _update_bracket(ab, fab, c, fc):
    fa, fb = fab
    idx = 0 if np.sign(fa) * np.sign(fc) > 0 else 1
    rx, rfx = (ab[idx], fab[idx])
    fab[idx] = fc
    ab[idx] = c
    return (rx, rfx)


def _compute_divided_differences(xvals, fvals, N=None, full=True, forward=True):
    if full:
        if forward:
            xvals = np.asarray(xvals)
        else:
            xvals = np.array(xvals)[::-1]
        M = len(xvals)
        N = M if N is None else min(N, M)
        DD = np.zeros([M, N])
        DD[:, 0] = fvals[:]
        for i in range(1, N):
            DD[i:, i] = np.diff(DD[i - 1:, i - 1]) / (xvals[i:] - xvals[:M - i])
        return DD
    xvals = np.asarray(xvals)
    dd = np.array(fvals)
    row = np.array(fvals)
    idx2Use = 0 if forward else -1
    dd[0] = fvals[idx2Use]
    for i in range(1, len(xvals)):
        denom = xvals[i:i + len(row) - 1] - xvals[:len(row) - 1]
        row = np.diff(row)[:] / denom
        dd[i] = row[idx2Use]
    return dd


def _interpolated_poly(xvals, fvals, x):
    xvals = np.asarray(xvals)
    N = len(xvals)
    Q = np.zeros([N, N])
    D = np.zeros([N, N])
    Q[:, 0] = fvals[:]
    D[:, 0] = fvals[:]
    for k in range(1, N):
        alpha = D[k:, k - 1] - Q[k - 1:N - 1, k - 1]
        diffik = xvals[0:N - k] - xvals[k:N]
        Q[k:, k] = (xvals[k:] - x) / diffik * alpha
        D[k:, k] = (xvals[:N - k] - x) / diffik * alpha
    return np.sum(Q[-1, 1:]) + Q[-1, 0]


def _inverse_poly_zero(a, b, c, d, fa, fb, fc, fd):
    return _interpolated_poly([fa, fb, fc, fd], [a, b, c, d], 0)


def _newton_quadratic(ab, fab, d, fd, k):
    a, b = ab
    fa, fb = fab
    _, B, A = _compute_divided_differences([a, b, d], [fa, fb, fd], forward=True, full=False)

    def _P(x):
        return (A * (x - b) + B) * (x - a) + fa
    if A == 0:
        r = a - fa / B
    else:
        r = a if np.sign(A) * np.sign(fa) > 0 else b
        for i in range(k):
            r1 = r - _P(r) / (B + A * (2 * r - a - b))
            if not ab[0] < r1 < ab[1]:
                if ab[0] < r < ab[1]:
                    return r
                r = sum(ab) / 2.0
                break
            r = r1
    return r


class TOMS748Solver:
    _MU = 0.5
    _K_MIN = 1
    _K_MAX = 100

    def __init__(self):
        self.f = None
        self.args = None
        self.function_calls = 0
        self.iterations = 0
        self.k = 2
        self.ab = [np.nan, np.nan]
        self.fab = [np.nan, np.nan]
        self.d = None
        self.fd = None
        self.e = None
        self.fe = None
        self.disp = False
        self.xtol = _xtol
        self.rtol = _rtol
        self.maxiter = _iter

    def configure(self, xtol, rtol, maxiter, disp, k):
        self.disp = disp
        self.xtol = xtol
        self.rtol = rtol
        self.maxiter = maxiter
        self.k = max(k, self._K_MIN)
        if self.k > self._K_MAX:
            msg = f'toms748: Overriding k: ->{self._K_MAX}'
            warnings.warn(msg, RuntimeWarning, stacklevel=3)
            self.k = self._K_MAX

    def _callf(self, x, error=True):
        fx = self.f(x, *self.args)
        self.function_calls += 1
        if not np.isfinite(fx) and error:
            raise ValueError(f'Invalid function value: f({x:f}) -> {fx} ')
        return fx

    def get_result(self, x, flag=_ECONVERGED):
        return (x, self.function_calls, self.iterations, flag)

    def _update_bracket(self, c, fc):
        return _update_bracket(self.ab, self.fab, c, fc)

    def start(self, f, a, b, args=()):
        self.function_calls = 0
        self.iterations = 0
        self.f = f
        self.args = args
        self.ab[:] = [a, b]
        if not np.isfinite(a) or np.imag(a) != 0:
            raise ValueError(f'Invalid x value: {a} ')
        if not np.isfinite(b) or np.imag(b) != 0:
            raise ValueError(f'Invalid x value: {b} ')
        fa = self._callf(a)
        if not np.isfinite(fa) or np.imag(fa) != 0:
            raise ValueError(f'Invalid function value: f({a:f}) -> {fa} ')
        if fa == 0:
            return (_ECONVERGED, a)
        fb = self._callf(b)
        if not np.isfinite(fb) or np.imag(fb) != 0:
            raise ValueError(f'Invalid function value: f({b:f}) -> {fb} ')
        if fb == 0:
            return (_ECONVERGED, b)
        if np.sign(fb) * np.sign(fa) > 0:
            raise ValueError(f'f(a) and f(b) must have different signs, but f({a:e})={fa:e}, f({b:e})={fb:e} ')
        self.fab[:] = [fa, fb]
        return (_EINPROGRESS, sum(self.ab) / 2.0)

    def get_status(self):
        a, b = self.ab[:2]
        if np.isclose(a, b, rtol=self.rtol, atol=self.xtol):
            return (_ECONVERGED, sum(self.ab) / 2.0)
        if self.iterations >= self.maxiter:
            return (_ECONVERR, sum(self.ab) / 2.0)
        return (_EINPROGRESS, sum(self.ab) / 2.0)

    def iterate(self):
        self.iterations += 1
        eps = np.finfo(float).eps
        d, fd, e, fe = (self.d, self.fd, self.e, self.fe)
        ab_width = self.ab[1] - self.ab[0]
        c = None
        for nsteps in range(2, self.k + 2):
            if _notclose(self.fab + [fd, fe], rtol=0, atol=32 * eps):
                c0 = _inverse_poly_zero(self.ab[0], self.ab[1], d, e, self.fab[0], self.fab[1], fd, fe)
                if self.ab[0] < c0 < self.ab[1]:
                    c = c0
            if c is None:
                c = _newton_quadratic(self.ab, self.fab, d, fd, nsteps)
            fc = self._callf(c)
            if fc == 0:
                return (_ECONVERGED, c)
            e, fe = (d, fd)
            d, fd = self._update_bracket(c, fc)
        uix = 0 if np.abs(self.fab[0]) < np.abs(self.fab[1]) else 1
        u, fu = (self.ab[uix], self.fab[uix])
        _, A = _compute_divided_differences(self.ab, self.fab, forward=uix == 0, full=False)
        c = u - 2 * fu / A
        if np.abs(c - u) > 0.5 * (self.ab[1] - self.ab[0]):
            c = sum(self.ab) / 2.0
        elif np.isclose(c, u, rtol=eps, atol=0):
            frs = np.frexp(self.fab)[1]
            if frs[uix] < frs[1 - uix] - 50:
                c = (31 * self.ab[uix] + self.ab[1 - uix]) / 32
            else:
                mm = 1 if uix == 0 else -1
                adj = mm * np.abs(c) * self.rtol + mm * self.xtol
                c = u + adj
            if not self.ab[0] < c < self.ab[1]:
                c = sum(self.ab) / 2.0
        fc = self._callf(c)
        if fc == 0:
            return (_ECONVERGED, c)
        e, fe = (d, fd)
        d, fd = self._update_bracket(c, fc)
        if self.ab[1] - self.ab[0] > self._MU * ab_width:
            e, fe = (d, fd)
            z = sum(self.ab) / 2.0
            fz = self._callf(z)
            if fz == 0:
                return (_ECONVERGED, z)
            d, fd = self._update_bracket(z, fz)
        self.d, self.fd = (d, fd)
        self.e, self.fe = (e, fe)
        status, xn = self.get_status()
        return (status, xn)

    def solve(self, f, a, b, args=(), xtol=_xtol, rtol=_rtol, k=2, maxiter=_iter, disp=True):
        self.configure(xtol=xtol, rtol=rtol, maxiter=maxiter, disp=disp, k=k)
        status, xn = self.start(f, a, b, args)
        if status == _ECONVERGED:
            return self.get_result(xn)
        c = _secant(self.ab, self.fab)
        if not self.ab[0] < c < self.ab[1]:
            c = sum(self.ab) / 2.0
        fc = self._callf(c)
        if fc == 0:
            return self.get_result(c)
        self.d, self.fd = self._update_bracket(c, fc)
        self.e, self.fe = (None, None)
        self.iterations += 1
        while True:
            status, xn = self.iterate()
            if status == _ECONVERGED:
                return self.get_result(xn)
            if status == _ECONVERR:
                fmt = 'Failed to converge after %d iterations, bracket is %s'
                if disp:
                    msg = fmt % (self.iterations + 1, self.ab)
                    raise RuntimeError(msg)
                return self.get_result(xn, _ECONVERR)


def toms748(f, a, b, args=(), k=1, xtol=_xtol, rtol=_rtol, maxiter=_iter, full_output=False, disp=True):
    if xtol <= 0:
        raise ValueError(f'xtol too small ({xtol:g} <= 0)')
    if rtol < _rtol / 4:
        raise ValueError(f'rtol too small ({rtol:g} < {_rtol / 4:g})')
    maxiter = operator.index(maxiter)
    if maxiter < 1:
        raise ValueError('maxiter must be greater than 0')
    if not np.isfinite(a):
        raise ValueError(f'a is not finite {a}')
    if not np.isfinite(b):
        raise ValueError(f'b is not finite {b}')
    if a >= b:
        raise ValueError(f'a and b are not an interval [{a}, {b}]')
    if not k >= 1:
        raise ValueError(f'k too small ({k} < 1)')
    if not isinstance(args, tuple):
        args = (args,)
    f = _wrap_nan_raise(f)
    solver = TOMS748Solver()
    result = solver.solve(f, a, b, args=args, k=k, xtol=xtol, rtol=rtol, maxiter=maxiter, disp=disp)
    x, function_calls, iterations, flag = result
    return _results_select(full_output, (x, function_calls, iterations, flag), 'toms748')
