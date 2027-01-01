# Copied from SciPy 1.18.1 by oracle/gen_tables_scipy_sources.py. Do not edit.
# Copyright (c) 2001-2002 Enthought, Inc. 2003, SciPy Developers; the licence
# is in crates/rsympy-scipy/LICENSE-SCIPY.
# From: integrate/_quadrature
import numpy as np

from scipy._copied.shared import _asarray, array_namespace, xp_promote, xp_result_type, xp_size, xp_swapaxes, xpx


def trapezoid(y, x=None, dx=1.0, axis=-1):
    xp = array_namespace(y)
    y = _asarray(y, xp=xp, subok=True)
    result_dtype = xp_result_type(y, force_floating=True, xp=xp)
    nd = y.ndim
    slice1 = [slice(None)] * nd
    slice2 = [slice(None)] * nd
    slice1[axis] = slice(1, None)
    slice2[axis] = slice(None, -1)
    if x is None:
        d = dx
    else:
        x = _asarray(x, xp=xp, subok=True)
        if x.ndim == 1:
            d = x[1:] - x[:-1]
            slice3 = [None] * nd
            slice3[axis] = slice(None)
            d = d[tuple(slice3)]
        else:
            x = xp.broadcast_to(x, y.shape)
            d = x[tuple(slice1)] - x[tuple(slice2)]
    try:
        ret = xp.sum(d * (y[tuple(slice1)] + y[tuple(slice2)]) / 2.0, axis=axis, dtype=result_dtype)
    except ValueError:
        d = xp.asarray(d)
        y = xp.asarray(y)
        ret = xp.sum(d * (y[tuple(slice1)] + y[tuple(slice2)]) / 2.0, axis=axis, dtype=result_dtype)
    return ret


def tupleset(t, i, value):
    l = list(t)
    l[i] = value
    return tuple(l)


def cumulative_trapezoid(y, x=None, dx=1.0, axis=-1, initial=None):
    xp = array_namespace(y)
    y = xp.asarray(y)
    if y.shape[axis] == 0:
        raise ValueError('At least one point is required along `axis`.')
    if x is None:
        d = dx
    else:
        x = xp.asarray(x)
        if x.ndim == 1:
            d = xp.diff(x)
            shape = [1] * y.ndim
            shape[axis] = -1
            d = xp.reshape(d, tuple(shape))
        elif len(x.shape) != len(y.shape):
            raise ValueError('If given, shape of x must be 1-D or the same as y.')
        else:
            d = xp.diff(x, axis=axis)
        if d.shape[axis] != y.shape[axis] - 1:
            raise ValueError('If given, length of x along axis must be the same as y.')
    nd = len(y.shape)
    slice1 = tupleset((slice(None),) * nd, axis, slice(1, None))
    slice2 = tupleset((slice(None),) * nd, axis, slice(None, -1))
    res = xp.cumulative_sum(d * (y[slice1] + y[slice2]) / 2.0, axis=axis)
    if initial is not None:
        if initial != 0:
            raise ValueError('`initial` must be `None` or `0`.')
        if not np.isscalar(initial):
            raise ValueError('`initial` parameter should be a scalar.')
        shape = list(res.shape)
        shape[axis] = 1
        res = xp.concat((xp.full(tuple(shape), initial, dtype=res.dtype), res), axis=axis)
    return res


def _basic_simpson(y, start, stop, x, dx, axis, *, xp):
    nd = y.ndim
    if start is None:
        start = 0
    step = 2
    slice_all = (slice(None),) * nd
    slice0 = tupleset(slice_all, axis, slice(start, stop, step))
    slice1 = tupleset(slice_all, axis, slice(start + 1, stop + 1, step))
    slice2 = tupleset(slice_all, axis, slice(start + 2, stop + 2, step))
    if x is None:
        result = dx / 3.0 * xp.sum(y[slice0] + 4.0 * y[slice1] + y[slice2], axis=axis)
    else:
        h = xp.diff(x, axis=axis)
        sl0 = tupleset(slice_all, axis, slice(start, stop, step))
        sl1 = tupleset(slice_all, axis, slice(start + 1, stop + 1, step))
        h0 = h[sl0] if xp_size(h) else h
        h1 = h[sl1] if xp_size(h) else h
        hsum = h0 + h1
        hprod = h0 * h1
        h0divh1 = xpx.apply_where(h1 != 0, (h0, h1), xp.divide, fill_value=0.0)
        tmp = hsum / 6.0 * (y[slice0] * (2.0 - xpx.apply_where(h0divh1 != 0, (xp.ones_like(h0divh1), h0divh1), xp.divide, fill_value=0.0)) + y[slice1] * (hsum * xpx.apply_where(hprod != 0, (hsum, hprod), xp.divide, fill_value=0.0)) + (y[slice2] if xp_size(y) > 1 else y[0:0, ...]) * (2.0 - h0divh1))
        result = xp.sum(tmp, axis=axis)
    return result


def simpson(y, x=None, *, dx=1.0, axis=-1):
    xp = array_namespace(y, x, dx)
    y, x, dx = xp_promote(y, x, dx, xp=xp)
    nd = y.ndim
    N = y.shape[axis]
    last_dx = dx
    if x is not None:
        if x.ndim == 1:
            shapex = [1] * nd
            shapex[axis] = x.shape[0]
            x = xp.reshape(x, tuple(shapex))
        elif x.ndim != y.ndim:
            raise ValueError('If given, shape of x must be 1-D or the same as y.')
        if x.shape[axis] != N:
            raise ValueError('If given, length of x along axis must be the same as y.')
    if N % 2 == 0:
        val = 0.0
        result = 0.0
        slice_all = (slice(None),) * nd
        if N == 2:
            slice1 = tupleset(slice_all, axis, -1)
            slice2 = tupleset(slice_all, axis, -2)
            if x is not None:
                last_dx = x[slice1] - x[slice2]
            val = 0.5 * last_dx * (y[slice1] + y[slice2])
        else:
            result = _basic_simpson(y, 0, N - 3, x, dx, axis, xp=xp)
            slice1 = tupleset(slice_all, axis, -1)
            slice2 = tupleset(slice_all, axis, -2)
            slice3 = tupleset(slice_all, axis, -3)
            h = xp.stack([dx, dx])
            if x is not None:
                hm2 = tupleset(slice_all, axis, slice(-2, -1, 1))
                hm1 = tupleset(slice_all, axis, slice(-1, None, 1))
                diffs = xp.diff(x, axis=axis)
                h = [xp.squeeze(diffs[hm2], axis=axis), xp.squeeze(diffs[hm1], axis=axis)]
            num = 2 * h[1] ** 2 + 3 * h[0] * h[1]
            den = 6 * (h[1] + h[0])
            alpha = xpx.apply_where(den != 0, (num, den), xp.divide, fill_value=0.0)
            num = h[1] ** 2 + 3.0 * h[0] * h[1]
            den = 6 * h[0]
            beta = xpx.apply_where(den != 0, (num, den), xp.divide, fill_value=0.0)
            num = 1 * h[1] ** 3
            den = 6 * h[0] * (h[0] + h[1])
            eta = xpx.apply_where(den != 0, (num, den), xp.divide, fill_value=0.0)
            result += alpha * y[slice1] + beta * y[slice2] - eta * y[slice3]
        result += val
    else:
        result = _basic_simpson(y, 0, N - 2, x, dx, axis, xp=xp)
    return result


def _cumulatively_sum_simpson_integrals(y, dx, integration_func, xp):
    sub_integrals_h1 = integration_func(y, dx)
    sub_integrals_h2 = xp.flip(integration_func(xp.flip(y, axis=-1), xp.flip(dx, axis=-1)), axis=-1)
    shape = list(sub_integrals_h1.shape)
    shape[-1] += 1
    sub_integrals = xp.empty(shape, dtype=xp.result_type(y, dx))
    sub_integrals[..., :-1:2] = sub_integrals_h1[..., ::2]
    sub_integrals[..., 1::2] = sub_integrals_h2[..., ::2]
    sub_integrals[..., -1] = sub_integrals_h2[..., -1]
    res = xp.cumulative_sum(sub_integrals, axis=-1)
    return res


def _cumulative_simpson_equal_intervals(y, dx):
    d = dx[..., :-1]
    f1 = y[..., :-2]
    f2 = y[..., 1:-1]
    f3 = y[..., 2:]
    return d / 3 * (5 * f1 / 4 + 2 * f2 - f3 / 4)


def _cumulative_simpson_unequal_intervals(y, dx):
    x21 = dx[..., :-1]
    x32 = dx[..., 1:]
    f1 = y[..., :-2]
    f2 = y[..., 1:-1]
    f3 = y[..., 2:]
    x31 = x21 + x32
    x21_x31 = x21 / x31
    x21_x32 = x21 / x32
    x21x21_x31x32 = x21_x31 * x21_x32
    coeff1 = 3 - x21_x31
    coeff2 = 3 + x21x21_x31x32 + x21_x31
    coeff3 = -x21x21_x31x32
    return x21 / 6 * (coeff1 * f1 + coeff2 * f2 + coeff3 * f3)


def cumulative_simpson(y, *, x=None, dx=1.0, axis=-1, initial=None):
    xp = array_namespace(y)
    y = xp_promote(y, force_floating=True, xp=xp)
    original_y = y
    original_shape = y.shape
    try:
        y = xp_swapaxes(y, axis, -1, xp)
    except IndexError as e:
        message = f'`axis={axis}` is not valid for `y` with `y.ndim={y.ndim}`.'
        raise ValueError(message) from e
    if y.shape[-1] < 3:
        res = cumulative_trapezoid(original_y, x, dx=dx, axis=axis, initial=None)
        res = xp_swapaxes(res, axis, -1, xp)
    elif x is not None:
        x = xp_promote(x, force_floating=True, xp=xp)
        message = 'If given, shape of `x` must be the same as `y` or 1-D with the same length as `y` along `axis`.'
        if not (x.shape == original_shape or (x.ndim == 1 and x.shape[0] == original_shape[axis])):
            raise ValueError(message)
        x = xp.broadcast_to(x, y.shape) if x.ndim == 1 else xp_swapaxes(x, axis, -1, xp)
        dx = xp.diff(x, axis=-1)
        if xp.any(dx <= 0):
            raise ValueError('Input x must be strictly increasing.')
        res = _cumulatively_sum_simpson_integrals(y, dx, _cumulative_simpson_unequal_intervals, xp)
    else:
        dx = xp_promote(xp.asarray(dx), force_floating=True, xp=xp)
        final_dx_shape = tupleset(original_shape, axis, original_shape[axis] - 1)
        alt_input_dx_shape = tupleset(original_shape, axis, 1)
        message = 'If provided, `dx` must either be a scalar or have the same shape as `y` but with only 1 point along `axis`.'
        if not (dx.ndim == 0 or dx.shape == alt_input_dx_shape):
            raise ValueError(message)
        dx = xp.broadcast_to(dx, final_dx_shape)
        dx = xp_swapaxes(dx, axis, -1, xp)
        res = _cumulatively_sum_simpson_integrals(y, dx, _cumulative_simpson_equal_intervals, xp)
    if initial is not None:
        initial = xp_promote(initial, force_floating=True, xp=xp)
        alt_initial_input_shape = tupleset(original_shape, axis, 1)
        message = 'If provided, `initial` must either be a scalar or have the same shape as `y` but with only 1 point along `axis`.'
        if not (initial.ndim == 0 or initial.shape == alt_initial_input_shape):
            raise ValueError(message)
        initial = xp.broadcast_to(initial, alt_initial_input_shape)
        initial = xp_swapaxes(initial, axis, -1, xp)
        res += initial
        res = xp.concat((initial, res), axis=-1)
    res = xp_swapaxes(res, -1, axis, xp)
    return res


def romb(y, dx=1.0, axis=-1, show=False):
    xp = array_namespace(y)
    y = xp.asarray(y)
    nd = len(y.shape)
    Nsamps = y.shape[axis]
    Ninterv = Nsamps - 1
    n = 1
    k = 0
    while n < Ninterv:
        n <<= 1
        k += 1
    if n != Ninterv:
        raise ValueError('Number of samples must be one plus a non-negative power of 2.')
    R = {}
    slice_all = (slice(None),) * nd
    slice0 = tupleset(slice_all, axis, 0)
    slicem1 = tupleset(slice_all, axis, -1)
    h = Ninterv * xp.asarray(dx, dtype=xp.float64)
    R[0, 0] = (y[slice0] + y[slicem1]) / 2.0 * h
    slice_R = slice_all
    start = stop = step = Ninterv
    for i in range(1, k + 1):
        start >>= 1
        slice_R = tupleset(slice_R, axis, slice(start, stop, step))
        step >>= 1
        R[i, 0] = 0.5 * (R[i - 1, 0] + h * xp.sum(y[slice_R], axis=axis))
        for j in range(1, i + 1):
            prev = R[i, j - 1]
            R[i, j] = prev + (prev - R[i - 1, j - 1]) / ((1 << 2 * j) - 1)
        h /= 2.0
    if show:
        if not np.isscalar(R[0, 0]):
            print('*** Printing table only supported for integrals' + ' of a single data set.')
        else:
            try:
                precis = show[0]
            except (TypeError, IndexError):
                precis = 5
            try:
                width = show[1]
            except (TypeError, IndexError):
                width = 8
            formstr = f'%{width}.{precis}f'
            title = 'Richardson Extrapolation Table for Romberg Integration'
            print(title, '=' * len(title), sep='\n', end='\n')
            for i in range(k + 1):
                for j in range(i + 1):
                    print(formstr % R[i, j], end=' ')
                print()
            print('=' * len(title))
    return R[k, k]
