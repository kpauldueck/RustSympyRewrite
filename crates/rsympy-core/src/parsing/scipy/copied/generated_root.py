# Copied from SciPy 1.18.1 by oracle/gen_tables_scipy_sources.py. Do not edit.
# Copyright (c) 2001-2002 Enthought, Inc. 2003, SciPy Developers; the licence
# is in crates/rsympy-scipy/LICENSE-SCIPY.
# From: optimize/_spectral, optimize/_root
import numpy as np
from warnings import warn
import collections
from scipy._copied.shared import _root_nonlin_solve
from scipy._copied.linesearch import _nonmonotone_line_search_cheng, _nonmonotone_line_search_cruz
from scipy._copied.result import MemoizeJac, OptimizeResult, _check_unknown_options
from scipy._copied.minpack import _root_hybr, leastsq


class _NoConvergence(Exception):
    pass


def _root_df_sane(func, x0, args=(), ftol=1e-08, fatol=1e-300, maxfev=1000, fnorm=None, callback=None, disp=False, M=10, eta_strategy=None, sigma_eps=1e-10, sigma_0=1.0, line_search='cruz', **unknown_options):
    _check_unknown_options(unknown_options)
    if line_search not in ('cheng', 'cruz'):
        raise ValueError(f"Invalid value {line_search!r} for 'line_search'")
    nexp = 2
    if eta_strategy is None:

        def eta_strategy(k, x, F):
            return f_0 / (1 + k) ** 2
    if fnorm is None:

        def fnorm(F):
            return f_k ** (1.0 / nexp)

    def fmerit(F):
        return np.linalg.norm(F) ** nexp
    nfev = [0]
    f, x_k, x_shape, f_k, F_k, is_complex = _wrap_func(func, x0, fmerit, nfev, maxfev, args)
    k = 0
    f_0 = f_k
    sigma_k = sigma_0
    F_0_norm = fnorm(F_k)
    prev_fs = collections.deque([f_k], M)
    Q = 1.0
    C = f_0
    converged = False
    message = 'too many function evaluations required'
    while True:
        F_k_norm = fnorm(F_k)
        if disp:
            print(f'iter {k}: ||F|| = {F_k_norm:g}, sigma = {sigma_k:g}')
        if callback is not None:
            callback(x_k, F_k)
        if F_k_norm < ftol * F_0_norm + fatol:
            message = 'successful convergence'
            converged = True
            break
        if abs(sigma_k) > 1 / sigma_eps:
            sigma_k = 1 / sigma_eps * np.sign(sigma_k)
        elif abs(sigma_k) < sigma_eps:
            sigma_k = sigma_eps
        d = -sigma_k * F_k
        eta = eta_strategy(k, x_k, F_k)
        try:
            if line_search == 'cruz':
                alpha, xp, fp, Fp = _nonmonotone_line_search_cruz(f, x_k, d, prev_fs, eta=eta)
            elif line_search == 'cheng':
                alpha, xp, fp, Fp, C, Q = _nonmonotone_line_search_cheng(f, x_k, d, f_k, C, Q, eta=eta)
        except _NoConvergence:
            break
        s_k = xp - x_k
        y_k = Fp - F_k
        sigma_k = np.vdot(s_k, s_k) / np.vdot(s_k, y_k)
        x_k = xp
        F_k = Fp
        f_k = fp
        if line_search == 'cruz':
            prev_fs.append(fp)
        k += 1
    x = _wrap_result(x_k, is_complex, shape=x_shape)
    F = _wrap_result(F_k, is_complex)
    result = OptimizeResult(x=x, success=converged, message=message, fun=F, nfev=nfev[0], nit=k, method='df-sane')
    return result


def _wrap_func(func, x0, fmerit, nfev_list, maxfev, args=()):
    x0 = np.asarray(x0)
    x0_shape = x0.shape
    F = np.asarray(func(x0, *args)).ravel()
    is_complex = np.iscomplexobj(x0) or np.iscomplexobj(F)
    x0 = x0.ravel()
    nfev_list[0] = 1
    if is_complex:

        def wrap_func(x):
            if nfev_list[0] >= maxfev:
                raise _NoConvergence()
            nfev_list[0] += 1
            z = _real2complex(x).reshape(x0_shape)
            v = np.asarray(func(z, *args)).ravel()
            F = _complex2real(v)
            f = fmerit(F)
            return (f, F)
        x0 = _complex2real(x0)
        F = _complex2real(F)
    else:

        def wrap_func(x):
            if nfev_list[0] >= maxfev:
                raise _NoConvergence()
            nfev_list[0] += 1
            x = x.reshape(x0_shape)
            F = np.asarray(func(x, *args)).ravel()
            f = fmerit(F)
            return (f, F)
    return (wrap_func, x0, x0_shape, fmerit(F), F, is_complex)


def _wrap_result(result, is_complex, shape=None):
    if is_complex:
        z = _real2complex(result)
    else:
        z = result
    if shape is not None:
        z = z.reshape(shape)
    return z


def _real2complex(x):
    return np.ascontiguousarray(x, dtype=float).view(np.complex128)


def _complex2real(z):
    return np.ascontiguousarray(z, dtype=complex).view(np.float64)


ROOT_METHODS = ['hybr', 'lm', 'broyden1', 'broyden2', 'anderson', 'linearmixing', 'diagbroyden', 'excitingmixing', 'krylov', 'df-sane']


def root(fun, x0, args=(), method='hybr', jac=None, tol=None, callback=None, options=None):

    def _wrapped_fun(*fargs):
        _wrapped_fun.nfev += 1
        return fun(*fargs)
    _wrapped_fun.nfev = 0
    if not isinstance(args, tuple):
        args = (args,)
    meth = method.lower()
    if options is None:
        options = {}
    if callback is not None and meth in ('hybr', 'lm'):
        warn(f'Method {method} does not accept callback.', RuntimeWarning, stacklevel=2)
    if not callable(jac) and meth in ('hybr', 'lm'):
        if bool(jac):
            fun = MemoizeJac(fun)
            jac = fun.derivative
        else:
            jac = None
    if tol is not None:
        options = dict(options)
        if meth in ('hybr', 'lm'):
            options.setdefault('xtol', tol)
        elif meth in ('df-sane',):
            options.setdefault('ftol', tol)
        elif meth in ('broyden1', 'broyden2', 'anderson', 'linearmixing', 'diagbroyden', 'excitingmixing', 'krylov'):
            options.setdefault('xtol', tol)
            options.setdefault('xatol', np.inf)
            options.setdefault('ftol', np.inf)
            options.setdefault('fatol', np.inf)
    if meth == 'hybr':
        sol = _root_hybr(_wrapped_fun, x0, args=args, jac=jac, **options)
    elif meth == 'lm':
        sol = _root_leastsq(_wrapped_fun, x0, args=args, jac=jac, **options)
    elif meth == 'df-sane':
        _warn_jac_unused(jac, method)
        sol = _root_df_sane(_wrapped_fun, x0, args=args, callback=callback, **options)
    elif meth in ('broyden1', 'broyden2', 'anderson', 'linearmixing', 'diagbroyden', 'excitingmixing', 'krylov'):
        _warn_jac_unused(jac, method)
        sol = _root_nonlin_solve(_wrapped_fun, x0, args=args, jac=jac, _method=meth, _callback=callback, **options)
    else:
        raise ValueError(f'Unknown solver {method}')
    sol.nfev = _wrapped_fun.nfev
    return sol


def _warn_jac_unused(jac, method):
    if jac is not None:
        warn(f'Method {method} does not use the jacobian (jac).', RuntimeWarning, stacklevel=2)


def _root_leastsq(fun, x0, args=(), jac=None, col_deriv=0, xtol=1.49012e-08, ftol=1.49012e-08, gtol=0.0, maxiter=0, eps=0.0, factor=100, diag=None, **unknown_options):
    nfev = 0

    def _wrapped_fun(*fargs):
        nonlocal nfev
        nfev += 1
        return fun(*fargs)
    _check_unknown_options(unknown_options)
    x, cov_x, info, msg, ier = leastsq(_wrapped_fun, x0, args=args, Dfun=jac, full_output=True, col_deriv=col_deriv, xtol=xtol, ftol=ftol, gtol=gtol, maxfev=maxiter, epsfcn=eps, factor=factor, diag=diag)
    sol = OptimizeResult(x=x, message=msg, status=ier, success=ier in (1, 2, 3, 4), cov_x=cov_x, fun=info.pop('fvec'), method='lm')
    sol.update(info)
    sol.nfev = nfev
    return sol
