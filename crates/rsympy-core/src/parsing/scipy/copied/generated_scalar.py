# Copied from SciPy 1.18.1 by oracle/gen_tables_scipy_sources.py. Do not edit.
# Copyright (c) 2001-2002 Enthought, Inc. 2003, SciPy Developers; the licence
# is in crates/rsympy-scipy/LICENSE-SCIPY.
# From: optimize/_optimize
import numpy as np
from numpy import sqrt
from scipy._copied.result import OptimizeResult, _check_unknown_options, _epsilon, _print_success_message_or_warn, _status_message, is_finite_scalar


def fminbound(func, x1, x2, args=(), xtol=1e-05, maxfun=500, full_output=0, disp=1):
    options = {'xatol': xtol, 'maxiter': maxfun, 'disp': disp}
    res = _minimize_scalar_bounded(func, (x1, x2), args, **options)
    if full_output:
        return (res['x'], res['fun'], res['status'], res['nfev'])
    else:
        return res['x']


def _minimize_scalar_bounded(func, bounds, args=(), xatol=1e-05, maxiter=500, disp=0, **unknown_options):
    _check_unknown_options(unknown_options)
    maxfun = maxiter
    if len(bounds) != 2:
        raise ValueError('bounds must have two elements.')
    x1, x2 = bounds
    if not (is_finite_scalar(x1) and is_finite_scalar(x2)):
        raise ValueError('Optimization bounds must be finite scalars.')
    if x1 > x2:
        raise ValueError('The lower bound exceeds the upper bound.')
    flag = 0
    header = ' Func-count     x          f(x)          Procedure'
    step = '       initial'
    sqrt_eps = sqrt(2.2e-16)
    golden_mean = 0.5 * (3.0 - sqrt(5.0))
    a, b = (x1, x2)
    fulc = a + golden_mean * (b - a)
    nfc, xf = (fulc, fulc)
    rat = e = 0.0
    x = xf
    fx = func(x, *args)
    num = 1
    fmin_data = (1, xf, fx)
    fu = np.inf
    ffulc = fnfc = fx
    xm = 0.5 * (a + b)
    tol1 = sqrt_eps * np.abs(xf) + xatol / 3.0
    tol2 = 2.0 * tol1
    if disp > 2:
        print(' ')
        print(header)
        print('%5.0f   %12.6g %12.6g %s' % (fmin_data + (step,)))
    while np.abs(xf - xm) > tol2 - 0.5 * (b - a):
        golden = 1
        if np.abs(e) > tol1:
            golden = 0
            r = (xf - nfc) * (fx - ffulc)
            q = (xf - fulc) * (fx - fnfc)
            p = (xf - fulc) * q - (xf - nfc) * r
            q = 2.0 * (q - r)
            if q > 0.0:
                p = -p
            q = np.abs(q)
            r = e
            e = rat
            if np.abs(p) < np.abs(0.5 * q * r) and p > q * (a - xf) and (p < q * (b - xf)):
                rat = (p + 0.0) / q
                x = xf + rat
                step = '       parabolic'
                if x - a < tol2 or b - x < tol2:
                    si = np.sign(xm - xf) + (xm - xf == 0)
                    rat = tol1 * si
            else:
                golden = 1
        if golden:
            if xf >= xm:
                e = a - xf
            else:
                e = b - xf
            rat = golden_mean * e
            step = '       golden'
        si = np.sign(rat) + (rat == 0)
        x = xf + si * np.maximum(np.abs(rat), tol1)
        fu = func(x, *args)
        num += 1
        fmin_data = (num, x, fu)
        if disp > 2:
            print('%5.0f   %12.6g %12.6g %s' % (fmin_data + (step,)))
        if fu <= fx:
            if x >= xf:
                a = xf
            else:
                b = xf
            fulc, ffulc = (nfc, fnfc)
            nfc, fnfc = (xf, fx)
            xf, fx = (x, fu)
        else:
            if x < xf:
                a = x
            else:
                b = x
            if fu <= fnfc or nfc == xf:
                fulc, ffulc = (nfc, fnfc)
                nfc, fnfc = (x, fu)
            elif fu <= ffulc or fulc == xf or fulc == nfc:
                fulc, ffulc = (x, fu)
        xm = 0.5 * (a + b)
        tol1 = sqrt_eps * np.abs(xf) + xatol / 3.0
        tol2 = 2.0 * tol1
        if num >= maxfun:
            flag = 1
            break
    if np.isnan(xf) or np.isnan(fx) or np.isnan(fu):
        flag = 2
    fval = fx
    if disp > 0:
        _endprint(x, flag, fval, maxfun, xatol, disp)
    result = OptimizeResult(fun=fval, status=flag, success=flag == 0, message={0: 'Solution found.', 1: 'Maximum number of function calls reached.', 2: _status_message['nan']}.get(flag, ''), x=xf, nfev=num, nit=num)
    return result


class Brent:

    def __init__(self, func, args=(), tol=1.48e-08, maxiter=500, full_output=0, disp=0):
        self.func = func
        self.args = args
        self.tol = tol
        self.maxiter = maxiter
        self._mintol = 1e-11
        self._cg = 0.381966
        self.xmin = None
        self.fval = None
        self.iter = 0
        self.funcalls = 0
        self.disp = disp

    def set_bracket(self, brack=None):
        self.brack = brack

    def get_bracket_info(self):
        func = self.func
        args = self.args
        brack = self.brack
        if brack is None:
            xa, xb, xc, fa, fb, fc, funcalls = bracket(func, args=args)
        elif len(brack) == 2:
            xa, xb, xc, fa, fb, fc, funcalls = bracket(func, xa=brack[0], xb=brack[1], args=args)
        elif len(brack) == 3:
            xa, xb, xc = brack
            if xa > xc:
                xc, xa = (xa, xc)
            if not (xa < xb and xb < xc):
                raise ValueError('Bracketing values (xa, xb, xc) do not fulfill this requirement: (xa < xb) and (xb < xc)')
            fa = func(*(xa,) + args)
            fb = func(*(xb,) + args)
            fc = func(*(xc,) + args)
            if not (fb < fa and fb < fc):
                raise ValueError('Bracketing values (xa, xb, xc) do not fulfill this requirement: (f(xb) < f(xa)) and (f(xb) < f(xc))')
            funcalls = 3
        else:
            raise ValueError('Bracketing interval must be length 2 or 3 sequence.')
        return (xa, xb, xc, fa, fb, fc, funcalls)

    def optimize(self):
        func = self.func
        xa, xb, xc, fa, fb, fc, funcalls = self.get_bracket_info()
        _mintol = self._mintol
        _cg = self._cg
        x = w = v = xb
        fw = fv = fx = fb
        if xa < xc:
            a = xa
            b = xc
        else:
            a = xc
            b = xa
        deltax = 0.0
        iter = 0
        if self.disp > 2:
            print(' ')
            print(f"{'Func-count':^12} {'x':^12} {'f(x)': ^12}")
            print(f'{funcalls:^12g} {x:^12.6g} {fx:^12.6g}')
        while iter < self.maxiter:
            tol1 = self.tol * np.abs(x) + _mintol
            tol2 = 2.0 * tol1
            xmid = 0.5 * (a + b)
            if np.abs(x - xmid) < tol2 - 0.5 * (b - a):
                break
            if np.abs(deltax) <= tol1:
                if x >= xmid:
                    deltax = a - x
                else:
                    deltax = b - x
                rat = _cg * deltax
            else:
                tmp1 = (x - w) * (fx - fv)
                tmp2 = (x - v) * (fx - fw)
                p = (x - v) * tmp2 - (x - w) * tmp1
                tmp2 = 2.0 * (tmp2 - tmp1)
                if tmp2 > 0.0:
                    p = -p
                tmp2 = np.abs(tmp2)
                dx_temp = deltax
                deltax = rat
                if p > tmp2 * (a - x) and p < tmp2 * (b - x) and (np.abs(p) < np.abs(0.5 * tmp2 * dx_temp)):
                    rat = p * 1.0 / tmp2
                    u = x + rat
                    if u - a < tol2 or b - u < tol2:
                        if xmid - x >= 0:
                            rat = tol1
                        else:
                            rat = -tol1
                else:
                    if x >= xmid:
                        deltax = a - x
                    else:
                        deltax = b - x
                    rat = _cg * deltax
            if np.abs(rat) < tol1:
                if rat >= 0:
                    u = x + tol1
                else:
                    u = x - tol1
            else:
                u = x + rat
            fu = func(*(u,) + self.args)
            funcalls += 1
            if fu > fx:
                if u < x:
                    a = u
                else:
                    b = u
                if fu <= fw or w == x:
                    v = w
                    w = u
                    fv = fw
                    fw = fu
                elif fu <= fv or v == x or v == w:
                    v = u
                    fv = fu
            else:
                if u >= x:
                    a = x
                else:
                    b = x
                v = w
                w = x
                x = u
                fv = fw
                fw = fx
                fx = fu
            if self.disp > 2:
                print(f'{funcalls:^12g} {x:^12.6g} {fx:^12.6g}')
            iter += 1
        self.xmin = x
        self.fval = fx
        self.iter = iter
        self.funcalls = funcalls

    def get_result(self, full_output=False):
        if full_output:
            return (self.xmin, self.fval, self.iter, self.funcalls)
        else:
            return self.xmin


def brent(func, args=(), brack=None, tol=1.48e-08, full_output=0, maxiter=500):
    options = {'xtol': tol, 'maxiter': maxiter}
    res = _minimize_scalar_brent(func, brack, args, **options)
    if full_output:
        return (res['x'], res['fun'], res['nit'], res['nfev'])
    else:
        return res['x']


def _minimize_scalar_brent(func, brack=None, args=(), xtol=1.48e-08, maxiter=500, disp=0, **unknown_options):
    _check_unknown_options(unknown_options)
    tol = xtol
    if tol < 0:
        raise ValueError(f'tolerance should be >= 0, got {tol!r}')
    brent = Brent(func=func, args=args, tol=tol, full_output=True, maxiter=maxiter, disp=disp)
    brent.set_bracket(brack)
    brent.optimize()
    x, fval, nit, nfev = brent.get_result(full_output=True)
    success = nit < maxiter and (not (np.isnan(x) or np.isnan(fval)))
    if success:
        message = f'\nOptimization terminated successfully;\nThe returned value satisfies the termination criteria\n(using xtol = {xtol} )'
    else:
        if nit >= maxiter:
            message = '\nMaximum number of iterations exceeded'
        if np.isnan(x) or np.isnan(fval):
            message = f"{_status_message['nan']}"
    if disp:
        _print_success_message_or_warn(not success, message)
    return OptimizeResult(fun=fval, x=x, nit=nit, nfev=nfev, success=success, message=message)


def golden(func, args=(), brack=None, tol=_epsilon, full_output=0, maxiter=5000):
    options = {'xtol': tol, 'maxiter': maxiter}
    res = _minimize_scalar_golden(func, brack, args, **options)
    if full_output:
        return (res['x'], res['fun'], res['nfev'])
    else:
        return res['x']


def _minimize_scalar_golden(func, brack=None, args=(), xtol=_epsilon, maxiter=5000, disp=0, **unknown_options):
    _check_unknown_options(unknown_options)
    tol = xtol
    if brack is None:
        xa, xb, xc, fa, fb, fc, funcalls = bracket(func, args=args)
    elif len(brack) == 2:
        xa, xb, xc, fa, fb, fc, funcalls = bracket(func, xa=brack[0], xb=brack[1], args=args)
    elif len(brack) == 3:
        xa, xb, xc = brack
        if xa > xc:
            xc, xa = (xa, xc)
        if not (xa < xb and xb < xc):
            raise ValueError('Bracketing values (xa, xb, xc) do not fulfill this requirement: (xa < xb) and (xb < xc)')
        fa = func(*(xa,) + args)
        fb = func(*(xb,) + args)
        fc = func(*(xc,) + args)
        if not (fb < fa and fb < fc):
            raise ValueError('Bracketing values (xa, xb, xc) do not fulfill this requirement: (f(xb) < f(xa)) and (f(xb) < f(xc))')
        funcalls = 3
    else:
        raise ValueError('Bracketing interval must be length 2 or 3 sequence.')
    _gR = 0.61803399
    _gC = 1.0 - _gR
    x3 = xc
    x0 = xa
    if np.abs(xc - xb) > np.abs(xb - xa):
        x1 = xb
        x2 = xb + _gC * (xc - xb)
    else:
        x2 = xb
        x1 = xb - _gC * (xb - xa)
    f1 = func(*(x1,) + args)
    f2 = func(*(x2,) + args)
    funcalls += 2
    nit = 0
    if disp > 2:
        print(' ')
        print(f"{'Func-count':^12} {'x':^12} {'f(x)': ^12}")
    for i in range(maxiter):
        if np.abs(x3 - x0) <= tol * (np.abs(x1) + np.abs(x2)):
            break
        if f2 < f1:
            x0 = x1
            x1 = x2
            x2 = _gR * x1 + _gC * x3
            f1 = f2
            f2 = func(*(x2,) + args)
        else:
            x3 = x2
            x2 = x1
            x1 = _gR * x2 + _gC * x0
            f2 = f1
            f1 = func(*(x1,) + args)
        funcalls += 1
        if disp > 2:
            if f1 < f2:
                xmin, fval = (x1, f1)
            else:
                xmin, fval = (x2, f2)
            print(f'{funcalls:^12g} {xmin:^12.6g} {fval:^12.6g}')
        nit += 1
    if f1 < f2:
        xmin = x1
        fval = f1
    else:
        xmin = x2
        fval = f2
    success = nit < maxiter and (not (np.isnan(fval) or np.isnan(xmin)))
    if success:
        message = f'\nOptimization terminated successfully;\nThe returned value satisfies the termination criteria\n(using xtol = {xtol} )'
    else:
        if nit >= maxiter:
            message = '\nMaximum number of iterations exceeded'
        if np.isnan(xmin) or np.isnan(fval):
            message = f"{_status_message['nan']}"
    if disp:
        _print_success_message_or_warn(not success, message)
    return OptimizeResult(fun=fval, nfev=funcalls, x=xmin, nit=nit, success=success, message=message)


def bracket(func, xa=0.0, xb=1.0, args=(), grow_limit=110.0, maxiter=1000):
    _gold = 1.618034
    _verysmall_num = 1e-21
    xa, xb = np.asarray([xa, xb])
    fa = func(*(xa,) + args)
    fb = func(*(xb,) + args)
    if fa < fb:
        xa, xb = (xb, xa)
        fa, fb = (fb, fa)
    xc = xb + _gold * (xb - xa)
    fc = func(*(xc,) + args)
    funcalls = 3
    iter = 0
    while fc < fb:
        tmp1 = (xb - xa) * (fb - fc)
        tmp2 = (xb - xc) * (fb - fa)
        val = tmp2 - tmp1
        if np.abs(val) < _verysmall_num:
            denom = 2.0 * _verysmall_num
        else:
            denom = 2.0 * val
        w = xb - ((xb - xc) * tmp2 - (xb - xa) * tmp1) / denom
        wlim = xb + grow_limit * (xc - xb)
        msg = 'No valid bracket was found before the iteration limit was reached. Consider trying different initial points or increasing `maxiter`.'
        if iter > maxiter:
            raise RuntimeError(msg)
        iter += 1
        if (w - xc) * (xb - w) > 0.0:
            fw = func(*(w,) + args)
            funcalls += 1
            if fw < fc:
                xa = xb
                xb = w
                fa = fb
                fb = fw
                break
            elif fw > fb:
                xc = w
                fc = fw
                break
            w = xc + _gold * (xc - xb)
            fw = func(*(w,) + args)
            funcalls += 1
        elif (w - wlim) * (wlim - xc) >= 0.0:
            w = wlim
            fw = func(*(w,) + args)
            funcalls += 1
        elif (w - wlim) * (xc - w) > 0.0:
            fw = func(*(w,) + args)
            funcalls += 1
            if fw < fc:
                xb = xc
                xc = w
                w = xc + _gold * (xc - xb)
                fb = fc
                fc = fw
                fw = func(*(w,) + args)
                funcalls += 1
        else:
            w = xc + _gold * (xc - xb)
            fw = func(*(w,) + args)
            funcalls += 1
        xa = xb
        xb = xc
        xc = w
        fa = fb
        fb = fc
        fc = fw
    cond1 = fb < fc and fb <= fa or (fb < fa and fb <= fc)
    cond2 = xa < xb < xc or xc < xb < xa
    cond3 = np.isfinite(xa) and np.isfinite(xb) and np.isfinite(xc)
    msg = 'The algorithm terminated without finding a valid bracket. Consider trying different initial points.'
    if not (cond1 and cond2 and cond3):
        e = BracketError(msg)
        e.data = (xa, xb, xc, fa, fb, fc, funcalls)
        raise e
    return (xa, xb, xc, fa, fb, fc, funcalls)


class BracketError(RuntimeError):
    pass


def _recover_from_bracket_error(solver, fun, bracket, args, **options):
    try:
        res = solver(fun, bracket, args, **options)
    except BracketError as e:
        msg = str(e)
        xa, xb, xc, fa, fb, fc, funcalls = e.data
        xs, fs = ([xa, xb, xc], [fa, fb, fc])
        if np.any(np.isnan([xs, fs])):
            x, fun = (np.nan, np.nan)
        else:
            imin = np.argmin(fs)
            x, fun = (xs[imin], fs[imin])
        return OptimizeResult(fun=fun, nfev=funcalls, x=x, nit=0, success=False, message=msg)
    return res


def _endprint(x, flag, fval, maxfun, xtol, disp):
    if flag == 0:
        if disp > 1:
            print('\nOptimization terminated successfully;\nThe returned value satisfies the termination criteria\n(using xtol = ', xtol, ')')
        return
    if flag == 1:
        msg = '\nMaximum number of function evaluations exceeded --- increase maxfun argument.\n'
    elif flag == 2:
        msg = f"\n{_status_message['nan']}"
    _print_success_message_or_warn(flag, msg)
    return
