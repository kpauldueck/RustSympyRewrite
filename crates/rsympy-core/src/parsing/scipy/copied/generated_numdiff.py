# Copied from SciPy 1.18.1 by oracle/gen_tables_scipy_sources.py. Do not edit.
# Copyright (c) 2001-2002 Enthought, Inc. 2003, SciPy Developers; the licence
# is in crates/rsympy-scipy/LICENSE-SCIPY.
# From: optimize/_numdiff
import numpy as np
import functools
from scipy._copied.shared import MapWrapper, _linear_operator_difference, _sparse_difference, array_namespace, group_columns, issparse, xp_result_type, xpx


def _adjust_scheme_to_bounds(x0, h, num_steps, scheme, lb, ub):
    if scheme == '1-sided':
        use_one_sided = np.ones_like(h, dtype=bool)
    elif scheme == '2-sided':
        h = np.abs(h)
        use_one_sided = np.zeros_like(h, dtype=bool)
    else:
        raise ValueError("`scheme` must be '1-sided' or '2-sided'.")
    if np.all((lb == -np.inf) & (ub == np.inf)):
        return (h, use_one_sided)
    h_total = h * num_steps
    h_adjusted = h.copy()
    lower_dist = x0 - lb
    upper_dist = ub - x0
    if scheme == '1-sided':
        x = x0 + h_total
        violated = (x < lb) | (x > ub)
        fitting = np.abs(h_total) <= np.maximum(lower_dist, upper_dist)
        h_adjusted[violated & fitting] *= -1
        forward = (upper_dist >= lower_dist) & ~fitting
        h_adjusted[forward] = upper_dist[forward] / num_steps
        backward = (upper_dist < lower_dist) & ~fitting
        h_adjusted[backward] = -lower_dist[backward] / num_steps
    elif scheme == '2-sided':
        central = (lower_dist >= h_total) & (upper_dist >= h_total)
        forward = (upper_dist >= lower_dist) & ~central
        h_adjusted[forward] = np.minimum(h[forward], 0.5 * upper_dist[forward] / num_steps)
        use_one_sided[forward] = True
        backward = (upper_dist < lower_dist) & ~central
        h_adjusted[backward] = -np.minimum(h[backward], 0.5 * lower_dist[backward] / num_steps)
        use_one_sided[backward] = True
        min_dist = np.minimum(upper_dist, lower_dist) / num_steps
        adjusted_central = ~central & (np.abs(h_adjusted) <= min_dist)
        h_adjusted[adjusted_central] = min_dist[adjusted_central]
        use_one_sided[adjusted_central] = False
    return (h_adjusted, use_one_sided)


@functools.lru_cache
def _eps_for_method(x0_dtype, f0_dtype, method):
    EPS = np.finfo(np.float64).eps
    x0_is_fp = False
    if np.issubdtype(x0_dtype, np.inexact):
        EPS = np.finfo(x0_dtype).eps
        x0_itemsize = np.dtype(x0_dtype).itemsize
        x0_is_fp = True
    if np.issubdtype(f0_dtype, np.inexact):
        f0_itemsize = np.dtype(f0_dtype).itemsize
        if x0_is_fp and f0_itemsize < x0_itemsize:
            EPS = np.finfo(f0_dtype).eps
    if method in ['2-point', 'cs']:
        return EPS ** 0.5
    elif method in ['3-point']:
        return EPS ** (1 / 3)
    else:
        raise RuntimeError("Unknown step method, should be one of {'2-point', '3-point', 'cs'}")


def _compute_absolute_step(rel_step, x0, f0, method):
    sign_x0 = (x0 >= 0).astype(x0.dtype) * 2 - 1
    rstep = _eps_for_method(x0.dtype, f0.dtype, method)
    default_abs_step = (rstep * sign_x0 * np.maximum(1.0, np.abs(x0))).astype(x0.dtype)
    if rel_step is None:
        abs_step = default_abs_step
    else:
        abs_step = (rel_step * sign_x0 * np.abs(x0)).astype(x0.dtype)
        dx = x0 + abs_step - x0
        abs_step = np.where(dx == 0, default_abs_step, abs_step)
    return abs_step


def _prepare_bounds(bounds, x0):
    lb, ub = (np.asarray(b, dtype=float) for b in bounds)
    if lb.ndim == 0:
        lb = np.resize(lb, x0.shape)
    if ub.ndim == 0:
        ub = np.resize(ub, x0.shape)
    return (lb, ub)


def approx_derivative(fun, x0, method='3-point', rel_step=None, abs_step=None, f0=None, bounds=(-np.inf, np.inf), sparsity=None, as_linear_operator=False, args=(), kwargs=None, full_output=False, workers=None):
    if method not in ['2-point', '3-point', 'cs']:
        raise ValueError(f"Unknown method '{method}'. ")
    info_dict = {'nfev': None}
    xp = array_namespace(x0)
    _x = xpx.atleast_nd(xp.asarray(x0), ndim=1, xp=xp)
    _dtype = xp.float64
    if xp.isdtype(_x.dtype, 'real floating'):
        _dtype = _x.dtype
    x0 = xp.astype(_x, _dtype)
    if x0.ndim > 1:
        raise ValueError('`x0` must have at most 1 dimension.')
    lb, ub = _prepare_bounds(bounds, x0)
    if lb.shape != x0.shape or ub.shape != x0.shape:
        raise ValueError('Inconsistent shapes between bounds and `x0`.')
    if as_linear_operator and (not (np.all(np.isinf(lb)) and np.all(np.isinf(ub)))):
        raise ValueError('Bounds not supported when `as_linear_operator` is True.')
    if kwargs is None:
        kwargs = {}
    fun_wrapped = _Fun_Wrapper(fun, x0, args, kwargs)
    nfev = _nfev = 0
    if f0 is None:
        f0 = fun_wrapped(x0)
        nfev = 1
    else:
        f0 = np.atleast_1d(f0)
        if f0.ndim > 1:
            raise ValueError('`f0` passed has more than 1 dimension.')
    if np.any((x0 < lb) | (x0 > ub)):
        raise ValueError('`x0` violates bound constraints.')
    if as_linear_operator:
        if rel_step is None:
            rel_step = _eps_for_method(x0.dtype, f0.dtype, method)
        J, _ = _linear_operator_difference(fun_wrapped, x0, f0, rel_step, method)
    else:
        if abs_step is None:
            h = _compute_absolute_step(rel_step, x0, f0, method)
        else:
            sign_x0 = (x0 >= 0).astype(x0.dtype) * 2 - 1
            h = abs_step
            dx = x0 + h - x0
            h = np.where(dx == 0, _eps_for_method(x0.dtype, f0.dtype, method) * sign_x0 * np.maximum(1.0, np.abs(x0)), h)
            h = h.astype(x0.dtype)
        if method == '2-point':
            h, use_one_sided = _adjust_scheme_to_bounds(x0, h, 1, '1-sided', lb, ub)
        elif method == '3-point':
            h, use_one_sided = _adjust_scheme_to_bounds(x0, h, 1, '2-sided', lb, ub)
        elif method == 'cs':
            use_one_sided = False
        workers = workers or map
        with MapWrapper(workers) as mf:
            if sparsity is None:
                J, _nfev = _dense_difference(fun_wrapped, x0, f0, h, use_one_sided, method, mf)
            else:
                if not issparse(sparsity) and len(sparsity) == 2:
                    structure, groups = sparsity
                else:
                    structure = sparsity
                    groups = group_columns(sparsity)
                if issparse(structure):
                    structure = structure.tocsc()
                else:
                    structure = np.atleast_2d(structure)
                groups = np.atleast_1d(groups)
                J, _nfev = _sparse_difference(fun_wrapped, x0, f0, h, use_one_sided, structure, groups, method, mf)
    if full_output:
        nfev += _nfev
        info_dict['nfev'] = nfev
        return (J, info_dict)
    else:
        return J


def _dense_difference(fun, x0, f0, h, use_one_sided, method, workers):
    m = f0.size
    n = x0.size
    nfev = 0
    result_type = xp_result_type(x0, f0, force_floating=True, xp=np)
    J_transposed = np.empty((n, m), dtype=result_type)
    if method == '2-point':

        def x_generator2(x0, h):
            for i in range(n):
                x1 = np.copy(x0)
                x1[i] = x0[i] + h[i]
                yield x1
        f_evals = workers(fun, x_generator2(x0, h))
        dx = [x0[i] + h[i] - x0[i] for i in range(n)]
        df = [f_eval - f0 for f_eval in f_evals]
        df_dx = [delf / delx for delf, delx in zip(df, dx)]
        nfev += len(df_dx)
    elif method == '3-point':

        def x_generator3(x0, h, use_one_sided):
            for i, one_sided in enumerate(use_one_sided):
                x1 = np.copy(x0)
                x2 = np.copy(x0)
                if one_sided:
                    x1[i] = x0[i] + h[i]
                    x2[i] = x0[i] + 2 * h[i]
                else:
                    x1[i] = x0[i] - h[i]
                    x2[i] = x0[i] + h[i]
                yield x1
                yield x2
        f_evals = iter(workers(fun, x_generator3(x0, h, use_one_sided)))
        gen = x_generator3(x0, h, use_one_sided)
        dx = list()
        df = list()
        for i, one_sided in enumerate(use_one_sided):
            l = next(gen)
            u = next(gen)
            f1 = next(f_evals)
            f2 = next(f_evals)
            if one_sided:
                dx.append(u[i] - x0[i])
                df.append(-3.0 * f0 + 4 * f1 - f2)
            else:
                dx.append(u[i] - l[i])
                df.append(f2 - f1)
        df_dx = [delf / delx for delf, delx in zip(df, dx)]
        nfev += 2 * len(df_dx)
    elif method == 'cs':

        def x_generator_cs(x0, h):
            for i in range(n):
                xc = x0.astype(complex, copy=True)
                xc[i] += h[i] * 1j
                yield xc
        f_evals = iter(workers(fun, x_generator_cs(x0, h)))
        df_dx = [f1.imag / hi for f1, hi in zip(f_evals, h)]
        nfev += len(df_dx)
    else:
        raise RuntimeError('Never be here.')
    for i, v in enumerate(df_dx):
        J_transposed[i] = v
    if m == 1:
        J_transposed = np.ravel(J_transposed)
    return (J_transposed.T, nfev)


class _Fun_Wrapper:

    def __init__(self, fun, x0, args, kwargs):
        self.fun = fun
        self.x0 = x0
        self.args = args
        self.kwargs = kwargs

    def __call__(self, x):
        xp = array_namespace(self.x0)
        if xp.isdtype(x.dtype, 'real floating'):
            x = xp.astype(x, self.x0.dtype)
        f = np.atleast_1d(self.fun(x, *self.args, **self.kwargs))
        if f.ndim > 1:
            raise RuntimeError('`fun` return value has more than 1 dimension.')
        return f
