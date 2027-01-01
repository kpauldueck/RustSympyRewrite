# Copied from SciPy 1.18.1 by oracle/gen_tables_scipy_sources.py. Do not edit.
# Copyright (c) 2001-2002 Enthought, Inc. 2003, SciPy Developers; the licence
# is in crates/rsympy-scipy/LICENSE-SCIPY.
# From: optimize/_minpack_py
import numpy as np
from numpy import asarray
from numpy import atleast_1d
from numpy import dtype
from numpy import finfo
from numpy import greater
from numpy import inexact
from numpy import inf
from numpy import issubdtype
from numpy import prod
from numpy import shape
from numpy import transpose
from numpy import triu
from numpy import zeros
import warnings
from scipy._copied.shared import LinAlgError, _asarray_validated, _contains_nan, _getfullargspec, _minpack, cholesky, get_lapack_funcs, solve_triangular, svd, xpx
from scipy._copied.result import Bounds, OptimizeResult, OptimizeWarning, _check_unknown_options
from scipy._copied.least_squares import least_squares, prepare_bounds


def _check_func(checker, argname, thefunc, x0, args, numinputs, output_shape=None):
    res = atleast_1d(thefunc(*(x0[:numinputs],) + args))
    if output_shape is not None and shape(res) != output_shape:
        if output_shape[0] != 1:
            if len(output_shape) > 1:
                if output_shape[1] == 1:
                    return shape(res)
            msg = f"{checker}: there is a mismatch between the input and output shape of the '{argname}' argument"
            func_name = getattr(thefunc, '__name__', None)
            if func_name:
                msg += f" '{func_name}'."
            else:
                msg += '.'
            msg += f' Shape should be {output_shape} but it is {shape(res)}.'
            raise TypeError(msg)
    if issubdtype(res.dtype, inexact):
        dt = res.dtype
    else:
        dt = dtype(float)
    return (shape(res), dt)


def fsolve(func, x0, args=(), fprime=None, full_output=False, col_deriv=False, xtol=1.49012e-08, maxfev=0, band=None, epsfcn=None, factor=100, diag=None):

    def _wrapped_func(*fargs):
        _wrapped_func.nfev += 1
        return func(*fargs)
    _wrapped_func.nfev = 0
    options = {'col_deriv': col_deriv, 'xtol': xtol, 'maxfev': maxfev, 'band': band, 'eps': epsfcn, 'factor': factor, 'diag': diag}
    res = _root_hybr(_wrapped_func, x0, args, jac=fprime, **options)
    res.nfev = _wrapped_func.nfev
    if full_output:
        x = res['x']
        info = {k: res.get(k) for k in ('nfev', 'njev', 'fjac', 'r', 'qtf') if k in res}
        info['fvec'] = res['fun']
        return (x, info, res['status'], res['message'])
    else:
        status = res['status']
        msg = res['message']
        if status == 0:
            raise TypeError(msg)
        elif status == 1:
            pass
        elif status in [2, 3, 4, 5]:
            warnings.warn(msg, RuntimeWarning, stacklevel=2)
        else:
            raise TypeError(msg)
        return res['x']


def _root_hybr(func, x0, args=(), jac=None, col_deriv=False, xtol=1.49012e-08, maxfev=0, band=None, eps=None, factor=100, diag=None, **unknown_options):
    _check_unknown_options(unknown_options)
    epsfcn = eps
    x0 = asarray(x0).flatten()
    n = len(x0)
    if not isinstance(args, tuple):
        args = (args,)
    shape, dtype = _check_func('fsolve', 'func', func, x0, args, n, (n,))
    if epsfcn is None:
        epsfcn = finfo(dtype).eps
    Dfun = jac
    if Dfun is None:
        if band is None:
            ml, mu = (-10, -10)
        else:
            ml, mu = band[:2]
        if maxfev == 0:
            maxfev = 200 * (n + 1)
        retval = _minpack._hybrd(func, x0, args, 1, xtol, maxfev, ml, mu, epsfcn, factor, diag)
    else:
        _check_func('fsolve', 'fprime', Dfun, x0, args, n, (n, n))
        if maxfev == 0:
            maxfev = 100 * (n + 1)
        retval = _minpack._hybrj(func, Dfun, x0, args, 1, col_deriv, xtol, maxfev, factor, diag)
    x, status = (retval[0], retval[-1])
    errors = {0: 'Improper input parameters were entered.', 1: 'The solution converged.', 2: f'The number of calls to function has reached maxfev = {maxfev}.', 3: f'xtol={xtol:f} is too small, no further improvement in the approximate\n solution is possible.', 4: 'The iteration is not making good progress, as measured by the \n improvement from the last five Jacobian evaluations.', 5: 'The iteration is not making good progress, as measured by the \n improvement from the last ten iterations.', 'unknown': 'An error occurred.'}
    info = retval[1]
    info['fun'] = info.pop('fvec')
    sol = OptimizeResult(x=x, success=status == 1, status=status, method='hybr')
    sol.update(info)
    try:
        sol['message'] = errors[status]
    except KeyError:
        sol['message'] = errors['unknown']
    return sol


LEASTSQ_SUCCESS = [1, 2, 3, 4]


LEASTSQ_FAILURE = [5, 6, 7, 8]


def leastsq(func, x0, args=(), Dfun=None, full_output=False, col_deriv=False, ftol=1.49012e-08, xtol=1.49012e-08, gtol=0.0, maxfev=0, epsfcn=None, factor=100, diag=None):
    x0 = asarray(x0).flatten()
    n = len(x0)
    if not isinstance(args, tuple):
        args = (args,)
    shape, dtype = _check_func('leastsq', 'func', func, x0, args, n)
    m = shape[0]
    if n > m:
        raise TypeError(f'Improper input: func input vector length N={n} must not exceed func output vector length M={m}')
    if epsfcn is None:
        epsfcn = finfo(dtype).eps
    if Dfun is None:
        if maxfev == 0:
            maxfev = 200 * (n + 1)
        retval = _minpack._lmdif(func, x0, args, full_output, ftol, xtol, gtol, maxfev, epsfcn, factor, diag)
    else:
        if col_deriv:
            _check_func('leastsq', 'Dfun', Dfun, x0, args, n, (n, m))
        else:
            _check_func('leastsq', 'Dfun', Dfun, x0, args, n, (m, n))
        if maxfev == 0:
            maxfev = 100 * (n + 1)
        retval = _minpack._lmder(func, Dfun, x0, args, full_output, col_deriv, ftol, xtol, gtol, maxfev, factor, diag)
    errors = {0: ['Improper input parameters.', TypeError], 1: [f'Both actual and predicted relative reductions in the sum of squares\n  are at most {ftol:f}', None], 2: [f'The relative error between two consecutive iterates is at most {xtol:f}', None], 3: [f'Both actual and predicted relative reductions in the sum of squares\n  are at most {ftol:f} and the relative error between two consecutive iterates is at \n  most {xtol:f}', None], 4: [f'The cosine of the angle between func(x) and any column of the\n  Jacobian is at most {gtol:f} in absolute value', None], 5: [f'Number of calls to function has reached maxfev = {maxfev}.', ValueError], 6: [f'ftol={ftol:f} is too small, no further reduction in the sum of squares\n  is possible.', ValueError], 7: [f'xtol={xtol:f} is too small, no further improvement in the approximate\n  solution is possible.', ValueError], 8: [f'gtol={gtol:f} is too small, func(x) is orthogonal to the columns of\n  the Jacobian to machine precision.', ValueError]}
    info = retval[-1]
    if full_output:
        cov_x = None
        if info in LEASTSQ_SUCCESS:
            perm = retval[1]['ipvt']
            n = len(perm)
            r = triu(transpose(retval[1]['fjac'])[:n, :])
            inv_triu = get_lapack_funcs('trtri', (r,))
            try:
                invR, trtri_info = inv_triu(r)
                if trtri_info != 0:
                    raise LinAlgError(f'trtri returned info {trtri_info}')
                invR[perm] = invR.copy()
                cov_x = invR @ invR.T
            except (LinAlgError, ValueError):
                pass
        return (retval[0], cov_x) + retval[1:-1] + (errors[info][0], info)
    else:
        if info in LEASTSQ_FAILURE:
            warnings.warn(errors[info][0], RuntimeWarning, stacklevel=2)
        elif info == 0:
            raise errors[info][1](errors[info][0])
        return (retval[0], info)


def _lightweight_memoizer(f):

    def _memoized_func(params):
        if _memoized_func.skip_lookup:
            return f(params)
        if np.all(_memoized_func.last_params == params):
            return _memoized_func.last_val
        elif _memoized_func.last_params is not None:
            _memoized_func.skip_lookup = True
        val = f(params)
        if _memoized_func.last_params is None:
            _memoized_func.last_params = np.copy(params)
            _memoized_func.last_val = val
        return val
    _memoized_func.last_params = None
    _memoized_func.last_val = None
    _memoized_func.skip_lookup = False
    return _memoized_func


def _wrap_func(func, xdata, ydata, transform):
    if transform is None:

        def func_wrapped(params):
            return func(xdata, *params) - ydata
    elif transform.size == 1 or transform.ndim == 1:

        def func_wrapped(params):
            return transform * (func(xdata, *params) - ydata)
    else:

        def func_wrapped(params):
            return solve_triangular(transform, func(xdata, *params) - ydata, lower=True)
    return func_wrapped


def _wrap_jac(jac, xdata, transform):
    if transform is None:

        def jac_wrapped(params):
            return jac(xdata, *params)
    elif transform.ndim == 1:

        def jac_wrapped(params):
            return transform[:, np.newaxis] * np.asarray(jac(xdata, *params))
    else:

        def jac_wrapped(params):
            return solve_triangular(transform, np.asarray(jac(xdata, *params)), lower=True)
    return jac_wrapped


def _initialize_feasible(lb, ub):
    p0 = np.ones_like(lb)
    lb_finite = np.isfinite(lb)
    ub_finite = np.isfinite(ub)
    mask = lb_finite & ub_finite
    p0[mask] = 0.5 * (lb[mask] + ub[mask])
    mask = lb_finite & ~ub_finite
    p0[mask] = lb[mask] + 1
    mask = ~lb_finite & ub_finite
    p0[mask] = ub[mask] - 1
    return p0


def curve_fit(f, xdata, ydata, p0=None, sigma=None, absolute_sigma=False, check_finite=None, bounds=(-np.inf, np.inf), method=None, jac=None, *, full_output=False, nan_policy=None, **kwargs):
    if p0 is None:
        sig = _getfullargspec(f)
        args = sig.args
        if len(args) < 2:
            raise ValueError('Unable to determine number of fit parameters.')
        n = len(args) - 1
    else:
        p0 = np.atleast_1d(p0)
        n = p0.size
    if isinstance(bounds, Bounds):
        lb, ub = (bounds.lb, bounds.ub)
    else:
        lb, ub = prepare_bounds(bounds, n)
    if p0 is None:
        p0 = _initialize_feasible(lb, ub)
    bounded_problem = np.any((lb > -np.inf) | (ub < np.inf))
    if method is None:
        if bounded_problem:
            method = 'trf'
        else:
            method = 'lm'
    if method == 'lm' and bounded_problem:
        raise ValueError("Method 'lm' only works for unconstrained problems. Use 'trf' or 'dogbox' instead.")
    if check_finite is None:
        check_finite = True if nan_policy is None else False
    if check_finite:
        ydata = np.asarray_chkfinite(ydata, float)
    else:
        ydata = np.asarray(ydata, float)
    if isinstance(xdata, (list, tuple, np.ndarray)):
        if check_finite:
            xdata = np.asarray_chkfinite(xdata, float)
        else:
            xdata = np.asarray(xdata, float)
    if ydata.size == 0:
        raise ValueError('`ydata` must not be empty!')
    if not check_finite and nan_policy is not None:
        if nan_policy == 'propagate':
            msg = "`nan_policy='propagate'` is not supported by this function."
            raise ValueError(msg)
        if nan_policy not in ('raise', 'omit'):
            msg = "nan_policy must be one of {None, 'raise', 'omit'}"
            raise ValueError(msg)
        x_contains_nan = _contains_nan(xdata, nan_policy)
        y_contains_nan = _contains_nan(ydata, nan_policy)
        if (x_contains_nan or y_contains_nan) and nan_policy == 'omit':
            has_nan = np.isnan(xdata)
            has_nan = has_nan.any(axis=tuple(range(has_nan.ndim - 1)))
            has_nan |= np.isnan(ydata)
            xdata = xdata[..., ~has_nan]
            ydata = ydata[~has_nan]
            if sigma is not None:
                sigma = np.asarray(sigma)
                if sigma.ndim == 1:
                    sigma = sigma[~has_nan]
                elif sigma.ndim == 2:
                    sigma = sigma[~has_nan, :]
                    sigma = sigma[:, ~has_nan]
    if sigma is not None:
        sigma = np.asarray(sigma)
        if sigma.size == 1 or sigma.shape == (ydata.size,):
            transform = 1.0 / sigma
        elif sigma.shape == (ydata.size, ydata.size):
            try:
                transform = cholesky(sigma, lower=True)
            except LinAlgError as e:
                raise ValueError('`sigma` must be positive definite.') from e
        else:
            raise ValueError('`sigma` has incorrect shape.')
    else:
        transform = None
    func = _lightweight_memoizer(_wrap_func(f, xdata, ydata, transform))
    if callable(jac):
        jac = _lightweight_memoizer(_wrap_jac(jac, xdata, transform))
    elif jac is None and method != 'lm':
        jac = '2-point'
    if 'args' in kwargs:
        raise ValueError("'args' is not a supported keyword argument.")
    if method == 'lm':
        if ydata.size != 1 and n > ydata.size:
            raise TypeError(f'The number of func parameters={n} must not exceed the number of data points={ydata.size}')
        res = leastsq(func, p0, Dfun=jac, full_output=True, **kwargs)
        popt, pcov, infodict, errmsg, ier = res
        ysize = len(infodict['fvec'])
        cost = np.sum(infodict['fvec'] ** 2)
        if ier not in [1, 2, 3, 4]:
            raise RuntimeError('Optimal parameters not found: ' + errmsg)
    else:
        if 'max_nfev' not in kwargs:
            kwargs['max_nfev'] = kwargs.pop('maxfev', None)
        res = least_squares(func, p0, jac=jac, bounds=bounds, method=method, **kwargs)
        if not res.success:
            raise RuntimeError('Optimal parameters not found: ' + res.message)
        infodict = dict(nfev=res.nfev, fvec=res.fun)
        ier = res.status
        errmsg = res.message
        ysize = len(res.fun)
        cost = 2 * res.cost
        popt = res.x
        _, s, VT = svd(res.jac, full_matrices=False)
        threshold = np.finfo(float).eps * max(res.jac.shape) * s[0]
        s = s[s > threshold]
        VT = VT[:s.size]
        pcov = np.dot(VT.T / s ** 2, VT)
    warn_cov = False
    if pcov is None or np.isnan(pcov).any():
        pcov = zeros((len(popt), len(popt)), dtype=float)
        pcov.fill(inf)
        warn_cov = True
    elif not absolute_sigma:
        if ysize > p0.size:
            s_sq = cost / (ysize - p0.size)
            pcov = pcov * s_sq
        else:
            pcov.fill(inf)
            warn_cov = True
    if warn_cov:
        warnings.warn('Covariance of the parameters could not be estimated', category=OptimizeWarning, stacklevel=2)
    if full_output:
        return (popt, pcov, infodict, errmsg, ier)
    else:
        return (popt, pcov)


def check_gradient(fcn, Dfcn, x0, args=(), col_deriv=False):
    x = atleast_1d(x0)
    n = len(x)
    x = x.reshape((n,))
    fvec = atleast_1d(fcn(x, *args))
    m = len(fvec)
    fvec = fvec.reshape((m,))
    ldfjac = m
    fjac = atleast_1d(Dfcn(x, *args))
    fjac = fjac.reshape((m, n))
    if not col_deriv:
        fjac = transpose(fjac)
    xp = zeros((n,), float)
    err = zeros((m,), float)
    fvecp = None
    _minpack._chkder(m, n, x, fvec, fjac, ldfjac, xp, fvecp, 1, err)
    fvecp = atleast_1d(fcn(xp, *args))
    fvecp = fvecp.reshape((m,))
    _minpack._chkder(m, n, x, fvec, fjac, ldfjac, xp, fvecp, 2, err)
    good = prod(greater(err, 0.5), axis=0)
    return (good, err)


def _del2(p0, p1, d):
    return p0 - np.square(p1 - p0) / d


def _relerr(actual, desired):
    return (actual - desired) / desired


def _fixed_point_helper(func, x0, args, xtol, maxiter, use_accel):
    p0 = x0
    for i in range(maxiter):
        p1 = func(p0, *args)
        if use_accel:
            p2 = func(p1, *args)
            d = p2 - 2.0 * p1 + p0
            p = xpx.apply_where(d != 0, (p0, p1, d), _del2, fill_value=p2)
        else:
            p = p1
        relerr = xpx.apply_where(p0 != 0, (p, p0), _relerr, fill_value=p)
        if np.all(np.abs(relerr) < xtol):
            return p
        p0 = p
    msg = f'Failed to converge after {maxiter} iterations, value is {p}'
    raise RuntimeError(msg)


def fixed_point(func, x0, args=(), xtol=1e-08, maxiter=500, method='del2'):
    use_accel = {'del2': True, 'iteration': False}[method]
    x0 = _asarray_validated(x0, as_inexact=True)
    return _fixed_point_helper(func, x0, args, xtol, maxiter, use_accel)
