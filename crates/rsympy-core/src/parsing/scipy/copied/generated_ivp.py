# Copied from SciPy 1.18.1 by oracle/gen_tables_scipy_sources.py. Do not edit.
# Copyright (c) 2001-2002 Enthought, Inc. 2003, SciPy Developers; the licence
# is in crates/rsympy-scipy/LICENSE-SCIPY.
# From: integrate/_ivp/base, integrate/_ivp/common, integrate/_ivp/dop853_coefficients, integrate/_ivp/rk, integrate/_ivp/radau, integrate/_ivp/bdf, integrate/_ivp/lsoda, integrate/_ivp/ivp
import numpy as np
from itertools import groupby
from warnings import warn
import inspect
from scipy._copied.shared import csc_array, csc_matrix, eye_array, find, group_columns, issparse, isspmatrix, lu_factor, lu_solve, ode, safely_cast_index_arrays, splu
from scipy._copied.result import OptimizeResult
from scipy._copied.zeros import brentq


def check_arguments(fun, y0, support_complex):
    y0 = np.asarray(y0)
    if np.issubdtype(y0.dtype, np.complexfloating):
        if not support_complex:
            raise ValueError('`y0` is complex, but the chosen solver does not support integration in a complex domain.')
        dtype = complex
    else:
        dtype = float
    y0 = y0.astype(dtype, copy=False)
    if y0.ndim != 1:
        raise ValueError('`y0` must be 1-dimensional.')
    if not np.isfinite(y0).all():
        raise ValueError('All components of the initial state `y0` must be finite.')

    def fun_wrapped(t, y):
        return np.asarray(fun(t, y), dtype=dtype)
    return (fun_wrapped, y0)


class OdeSolver:
    TOO_SMALL_STEP = 'Required step size is less than spacing between numbers.'

    def __init__(self, fun, t0, y0, t_bound, vectorized, support_complex=False):
        self.t_old = None
        self.t = t0
        self._fun, self.y = check_arguments(fun, y0, support_complex)
        self.t_bound = t_bound
        self.vectorized = vectorized
        if vectorized:

            def fun_single(t, y):
                return self._fun(t, y[:, None]).ravel()
            fun_vectorized = self._fun
        else:
            fun_single = self._fun

            def fun_vectorized(t, y):
                f = np.empty_like(y)
                for i, yi in enumerate(y.T):
                    f[:, i] = self._fun(t, yi)
                return f

        def fun(t, y):
            self.nfev += 1
            return self.fun_single(t, y)
        self.fun = fun
        self.fun_single = fun_single
        self.fun_vectorized = fun_vectorized
        self.direction = np.sign(t_bound - t0) if t_bound != t0 else 1
        self.n = self.y.size
        self.status = 'running'
        self.nfev = 0
        self.njev = 0
        self.nlu = 0

    @property
    def step_size(self):
        if self.t_old is None:
            return None
        else:
            return np.abs(self.t - self.t_old)

    def step(self):
        if self.status != 'running':
            raise RuntimeError('Attempt to step on a failed or finished solver.')
        if self.n == 0 or self.t == self.t_bound:
            self.t_old = self.t
            self.t = self.t_bound
            message = None
            self.status = 'finished'
        else:
            t = self.t
            success, message = self._step_impl()
            if not success:
                self.status = 'failed'
            else:
                self.t_old = t
                if self.direction * (self.t - self.t_bound) >= 0:
                    self.status = 'finished'
        return message

    def dense_output(self):
        if self.t_old is None:
            raise RuntimeError('Dense output is available after a successful step was made.')
        if self.n == 0 or self.t == self.t_old:
            return ConstantDenseOutput(self.t_old, self.t, self.y)
        else:
            return self._dense_output_impl()

    def _step_impl(self):
        raise NotImplementedError

    def _dense_output_impl(self):
        raise NotImplementedError


class DenseOutput:

    def __init__(self, t_old, t):
        self.t_old = t_old
        self.t = t
        self.t_min = min(t, t_old)
        self.t_max = max(t, t_old)

    def __call__(self, t):
        t = np.asarray(t)
        if t.ndim > 1:
            raise ValueError('`t` must be a float or a 1-D array.')
        return self._call_impl(t)

    def _call_impl(self, t):
        raise NotImplementedError


class ConstantDenseOutput(DenseOutput):

    def __init__(self, t_old, t, value):
        super().__init__(t_old, t)
        self.value = value

    def _call_impl(self, t):
        if t.ndim == 0:
            return self.value
        else:
            ret = np.empty((self.value.shape[0], t.shape[0]))
            ret[:] = self.value[:, None]
            return ret


EPS = np.finfo(float).eps


def validate_first_step(first_step, t0, t_bound):
    if first_step <= 0:
        raise ValueError('`first_step` must be positive.')
    if first_step > np.abs(t_bound - t0):
        raise ValueError('`first_step` exceeds bounds.')
    return first_step


def validate_max_step(max_step):
    if max_step <= 0:
        raise ValueError('`max_step` must be positive.')
    return max_step


def warn_extraneous(extraneous):
    if extraneous:
        warn(f"The following arguments have no effect for a chosen solver: {', '.join((f'`{x}`' for x in extraneous))}.", stacklevel=3)


def validate_tol(rtol, atol, n):
    if np.any(rtol < 100 * EPS):
        warn(f'At least one element of `rtol` is too small. Setting `rtol = np.maximum(rtol, {100 * EPS})`.', stacklevel=3)
        rtol = np.maximum(rtol, 100 * EPS)
    atol = np.asarray(atol)
    if atol.ndim > 0 and atol.shape != (n,):
        raise ValueError('`atol` has wrong shape.')
    if np.any(atol < 0):
        raise ValueError('`atol` must be positive.')
    return (rtol, atol)


def norm(x):
    return np.linalg.norm(x) / x.size ** 0.5


def select_initial_step(fun, t0, y0, t_bound, max_step, f0, direction, order, rtol, atol):
    if y0.size == 0:
        return np.inf
    interval_length = abs(t_bound - t0)
    if interval_length == 0.0:
        return 0.0
    scale = atol + np.abs(y0) * rtol
    d0 = norm(y0 / scale)
    d1 = norm(f0 / scale)
    if d0 < 1e-05 or d1 < 1e-05:
        h0 = 1e-06
    else:
        h0 = 0.01 * d0 / d1
    h0 = min(h0, interval_length)
    y1 = y0 + h0 * direction * f0
    f1 = fun(t0 + h0 * direction, y1)
    d2 = norm((f1 - f0) / scale) / h0
    if d1 <= 1e-15 and d2 <= 1e-15:
        h1 = max(1e-06, h0 * 0.001)
    else:
        h1 = (0.01 / max(d1, d2)) ** (1 / (order + 1))
    return min(100 * h0, h1, interval_length, max_step)


class OdeSolution:

    def __init__(self, ts, interpolants, alt_segment=False):
        ts = np.asarray(ts)
        d = np.diff(ts)
        if not (ts.size == 2 and ts[0] == ts[-1] or np.all(d > 0) or np.all(d < 0)):
            raise ValueError('`ts` must be strictly increasing or decreasing.')
        self.n_segments = len(interpolants)
        if ts.shape != (self.n_segments + 1,):
            raise ValueError("Numbers of time stamps and interpolants don't match.")
        self.ts = ts
        self.interpolants = interpolants
        if ts[-1] >= ts[0]:
            self.t_min = ts[0]
            self.t_max = ts[-1]
            self.ascending = True
            self.side = 'right' if alt_segment else 'left'
            self.ts_sorted = ts
        else:
            self.t_min = ts[-1]
            self.t_max = ts[0]
            self.ascending = False
            self.side = 'left' if alt_segment else 'right'
            self.ts_sorted = ts[::-1]

    def _call_single(self, t):
        ind = np.searchsorted(self.ts_sorted, t, side=self.side)
        segment = min(max(ind - 1, 0), self.n_segments - 1)
        if not self.ascending:
            segment = self.n_segments - 1 - segment
        return self.interpolants[segment](t)

    def __call__(self, t):
        t = np.asarray(t)
        if t.ndim == 0:
            return self._call_single(t)
        order = np.argsort(t)
        reverse = np.empty_like(order)
        reverse[order] = np.arange(order.shape[0])
        t_sorted = t[order]
        segments = np.searchsorted(self.ts_sorted, t_sorted, side=self.side)
        segments -= 1
        segments[segments < 0] = 0
        segments[segments > self.n_segments - 1] = self.n_segments - 1
        if not self.ascending:
            segments = self.n_segments - 1 - segments
        ys = []
        group_start = 0
        for segment, group in groupby(segments):
            group_end = group_start + len(list(group))
            y = self.interpolants[segment](t_sorted[group_start:group_end])
            ys.append(y)
            group_start = group_end
        ys = np.hstack(ys)
        ys = ys[:, reverse]
        return ys


NUM_JAC_DIFF_REJECT = EPS ** 0.875


NUM_JAC_DIFF_SMALL = EPS ** 0.75


NUM_JAC_DIFF_BIG = EPS ** 0.25


NUM_JAC_MIN_FACTOR = 1000.0 * EPS


NUM_JAC_FACTOR_INCREASE = 10


NUM_JAC_FACTOR_DECREASE = 0.1


def num_jac(fun, t, y, f, threshold, factor, sparsity=None):
    y = np.asarray(y)
    n = y.shape[0]
    if n == 0:
        return (np.empty((0, 0)), factor)
    if factor is None:
        factor = np.full(n, EPS ** 0.5)
    else:
        factor = factor.copy()
    f_sign = 2 * (np.real(f) >= 0).astype(float) - 1
    y_scale = f_sign * np.maximum(threshold, np.abs(y))
    h = y + factor * y_scale - y
    for i in np.nonzero(h == 0)[0]:
        while h[i] == 0:
            factor[i] *= 10
            h[i] = y[i] + factor[i] * y_scale[i] - y[i]
    if sparsity is None:
        return _dense_num_jac(fun, t, y, f, h, factor, y_scale)
    else:
        structure, groups = sparsity
        return _sparse_num_jac(fun, t, y, f, h, factor, y_scale, structure, groups)


def _dense_num_jac(fun, t, y, f, h, factor, y_scale):
    n = y.shape[0]
    h_vecs = np.diag(h)
    f_new = fun(t, y[:, None] + h_vecs)
    diff = f_new - f[:, None]
    max_ind = np.argmax(np.abs(diff), axis=0)
    r = np.arange(n)
    max_diff = np.abs(diff[max_ind, r])
    scale = np.maximum(np.abs(f[max_ind]), np.abs(f_new[max_ind, r]))
    diff_too_small = max_diff < NUM_JAC_DIFF_REJECT * scale
    if np.any(diff_too_small):
        ind, = np.nonzero(diff_too_small)
        new_factor = NUM_JAC_FACTOR_INCREASE * factor[ind]
        h_new = y[ind] + new_factor * y_scale[ind] - y[ind]
        h_vecs[ind, ind] = h_new
        f_new = fun(t, y[:, None] + h_vecs[:, ind])
        diff_new = f_new - f[:, None]
        max_ind = np.argmax(np.abs(diff_new), axis=0)
        r = np.arange(ind.shape[0])
        max_diff_new = np.abs(diff_new[max_ind, r])
        scale_new = np.maximum(np.abs(f[max_ind]), np.abs(f_new[max_ind, r]))
        update = max_diff[ind] * scale_new < max_diff_new * scale[ind]
        if np.any(update):
            update, = np.nonzero(update)
            update_ind = ind[update]
            factor[update_ind] = new_factor[update]
            h[update_ind] = h_new[update]
            diff[:, update_ind] = diff_new[:, update]
            scale[update_ind] = scale_new[update]
            max_diff[update_ind] = max_diff_new[update]
    diff /= h
    factor[max_diff < NUM_JAC_DIFF_SMALL * scale] *= NUM_JAC_FACTOR_INCREASE
    factor[max_diff > NUM_JAC_DIFF_BIG * scale] *= NUM_JAC_FACTOR_DECREASE
    factor = np.maximum(factor, NUM_JAC_MIN_FACTOR)
    return (diff, factor)


def _sparse_num_jac(fun, t, y, f, h, factor, y_scale, structure, groups):
    n = y.shape[0]
    n_groups = np.max(groups) + 1
    h_vecs = np.empty((n_groups, n), dtype=h.dtype)
    for group in range(n_groups):
        e = np.equal(group, groups)
        h_vecs[group] = h * e
    h_vecs = h_vecs.T
    f_new = fun(t, y[:, None] + h_vecs)
    df = f_new - f[:, None]
    i, j, _ = find(structure)
    diff = csc_array((df[i, groups[j]], (i, j)), shape=(n, n))
    max_ind = np.array(abs(diff).argmax(axis=0)).ravel()
    r = np.arange(n)
    max_diff = np.asarray(np.abs(diff[max_ind, r])).ravel()
    scale = np.maximum(np.abs(f[max_ind]), np.abs(f_new[max_ind, groups[r]]))
    diff_too_small = max_diff < NUM_JAC_DIFF_REJECT * scale
    if np.any(diff_too_small):
        ind, = np.nonzero(diff_too_small)
        new_factor = NUM_JAC_FACTOR_INCREASE * factor[ind]
        h_new = y[ind] + new_factor * y_scale[ind] - y[ind]
        h_new_all = np.zeros(n, dtype=h.dtype)
        h_new_all[ind] = h_new
        groups_unique = np.unique(groups[ind])
        groups_map = np.empty(n_groups, dtype=int)
        h_vecs = np.empty((groups_unique.shape[0], n), dtype=h.dtype)
        for k, group in enumerate(groups_unique):
            e = np.equal(group, groups)
            h_vecs[k] = h_new_all * e
            groups_map[group] = k
        h_vecs = h_vecs.T
        f_new = fun(t, y[:, None] + h_vecs)
        df = f_new - f[:, None]
        i, j, _ = find(structure[:, ind])
        diff_new = csc_array((df[i, groups_map[groups[ind[j]]]], (i, j)), shape=(n, ind.shape[0]))
        max_ind_new = np.array(abs(diff_new).argmax(axis=0)).ravel()
        r = np.arange(ind.shape[0])
        max_diff_new = np.asarray(np.abs(diff_new[max_ind_new, r])).ravel()
        scale_new = np.maximum(np.abs(f[max_ind_new]), np.abs(f_new[max_ind_new, groups_map[groups[ind]]]))
        update = max_diff[ind] * scale_new < max_diff_new * scale[ind]
        if np.any(update):
            update, = np.nonzero(update)
            update_ind = ind[update]
            factor[update_ind] = new_factor[update]
            h[update_ind] = h_new[update]
            diff[:, update_ind] = diff_new[:, update]
            scale[update_ind] = scale_new[update]
            max_diff[update_ind] = max_diff_new[update]
    diff.data /= np.repeat(h, np.diff(diff.indptr))
    factor[max_diff < NUM_JAC_DIFF_SMALL * scale] *= NUM_JAC_FACTOR_INCREASE
    factor[max_diff > NUM_JAC_DIFF_BIG * scale] *= NUM_JAC_FACTOR_DECREASE
    factor = np.maximum(factor, NUM_JAC_MIN_FACTOR)
    if isspmatrix(structure):
        diff = csc_matrix(diff)
    return (diff, factor)


_dop853_N_STAGES = 12


_dop853_N_STAGES_EXTENDED = 16


_dop853_INTERPOLATOR_POWER = 7


_dop853_C = np.array([0.0, 0.05260015195876773, 0.0789002279381516, 0.1183503419072274, 0.2816496580927726, 0.3333333333333333, 0.25, 0.3076923076923077, 0.6512820512820513, 0.6, 0.8571428571428571, 1.0, 1.0, 0.1, 0.2, 0.7777777777777778])


_dop853_A = np.zeros((_dop853_N_STAGES_EXTENDED, _dop853_N_STAGES_EXTENDED))


_dop853_A[1, 0] = 0.05260015195876773


_dop853_A[2, 0] = 0.0197250569845379


_dop853_A[2, 1] = 0.0591751709536137


_dop853_A[3, 0] = 0.02958758547680685


_dop853_A[3, 2] = 0.08876275643042054


_dop853_A[4, 0] = 0.2413651341592667


_dop853_A[4, 2] = -0.8845494793282861


_dop853_A[4, 3] = 0.924834003261792


_dop853_A[5, 0] = 0.037037037037037035


_dop853_A[5, 3] = 0.17082860872947386


_dop853_A[5, 4] = 0.12546768756682242


_dop853_A[6, 0] = 0.037109375


_dop853_A[6, 3] = 0.17025221101954405


_dop853_A[6, 4] = 0.06021653898045596


_dop853_A[6, 5] = -0.017578125


_dop853_A[7, 0] = 0.03709200011850479


_dop853_A[7, 3] = 0.17038392571223998


_dop853_A[7, 4] = 0.10726203044637328


_dop853_A[7, 5] = -0.015319437748624402


_dop853_A[7, 6] = 0.008273789163814023


_dop853_A[8, 0] = 0.6241109587160757


_dop853_A[8, 3] = -3.3608926294469414


_dop853_A[8, 4] = -0.868219346841726


_dop853_A[8, 5] = 27.59209969944671


_dop853_A[8, 6] = 20.154067550477894


_dop853_A[8, 7] = -43.48988418106996


_dop853_A[9, 0] = 0.47766253643826434


_dop853_A[9, 3] = -2.4881146199716677


_dop853_A[9, 4] = -0.590290826836843


_dop853_A[9, 5] = 21.230051448181193


_dop853_A[9, 6] = 15.279233632882423


_dop853_A[9, 7] = -33.28821096898486


_dop853_A[9, 8] = -0.020331201708508627


_dop853_A[10, 0] = -0.9371424300859873


_dop853_A[10, 3] = 5.186372428844064


_dop853_A[10, 4] = 1.0914373489967295


_dop853_A[10, 5] = -8.149787010746927


_dop853_A[10, 6] = -18.52006565999696


_dop853_A[10, 7] = 22.739487099350505


_dop853_A[10, 8] = 2.4936055526796523


_dop853_A[10, 9] = -3.0467644718982196


_dop853_A[11, 0] = 2.273310147516538


_dop853_A[11, 3] = -10.53449546673725


_dop853_A[11, 4] = -2.0008720582248625


_dop853_A[11, 5] = -17.9589318631188


_dop853_A[11, 6] = 27.94888452941996


_dop853_A[11, 7] = -2.8589982771350235


_dop853_A[11, 8] = -8.87285693353063


_dop853_A[11, 9] = 12.360567175794303


_dop853_A[11, 10] = 0.6433927460157636


_dop853_A[12, 0] = 0.054293734116568765


_dop853_A[12, 5] = 4.450312892752409


_dop853_A[12, 6] = 1.8915178993145003


_dop853_A[12, 7] = -5.801203960010585


_dop853_A[12, 8] = 0.3111643669578199


_dop853_A[12, 9] = -0.1521609496625161


_dop853_A[12, 10] = 0.20136540080403034


_dop853_A[12, 11] = 0.04471061572777259


_dop853_A[13, 0] = 0.056167502283047954


_dop853_A[13, 6] = 0.25350021021662483


_dop853_A[13, 7] = -0.2462390374708025


_dop853_A[13, 8] = -0.12419142326381637


_dop853_A[13, 9] = 0.15329179827876568


_dop853_A[13, 10] = 0.00820105229563469


_dop853_A[13, 11] = 0.007567897660545699


_dop853_A[13, 12] = -0.008298


_dop853_A[14, 0] = 0.03183464816350214


_dop853_A[14, 5] = 0.028300909672366776


_dop853_A[14, 6] = 0.053541988307438566


_dop853_A[14, 7] = -0.05492374857139099


_dop853_A[14, 10] = -0.00010834732869724932


_dop853_A[14, 11] = 0.0003825710908356584


_dop853_A[14, 12] = -0.00034046500868740456


_dop853_A[14, 13] = 0.1413124436746325


_dop853_A[15, 0] = -0.42889630158379194


_dop853_A[15, 5] = -4.697621415361164


_dop853_A[15, 6] = 7.683421196062599


_dop853_A[15, 7] = 4.06898981839711


_dop853_A[15, 8] = 0.3567271874552811


_dop853_A[15, 12] = -0.0013990241651590145


_dop853_A[15, 13] = 2.9475147891527724


_dop853_A[15, 14] = -9.15095847217987


_dop853_B = _dop853_A[_dop853_N_STAGES, :_dop853_N_STAGES]


_dop853_E3 = np.zeros(_dop853_N_STAGES + 1)


_dop853_E3[:-1] = _dop853_B.copy()


_dop853_E3[0] -= 0.2440944881889764


_dop853_E3[8] -= 0.7338466882816118


_dop853_E3[11] -= 0.022058823529411766


_dop853_E5 = np.zeros(_dop853_N_STAGES + 1)


_dop853_E5[0] = 0.01312004499419488


_dop853_E5[5] = -1.2251564463762044


_dop853_E5[6] = -0.4957589496572502


_dop853_E5[7] = 1.6643771824549864


_dop853_E5[8] = -0.35032884874997366


_dop853_E5[9] = 0.3341791187130175


_dop853_E5[10] = 0.08192320648511571


_dop853_E5[11] = -0.022355307863886294


_dop853_D = np.zeros((_dop853_INTERPOLATOR_POWER - 3, _dop853_N_STAGES_EXTENDED))


_dop853_D[0, 0] = -8.428938276109013


_dop853_D[0, 5] = 0.5667149535193777


_dop853_D[0, 6] = -3.0689499459498917


_dop853_D[0, 7] = 2.38466765651207


_dop853_D[0, 8] = 2.117034582445028


_dop853_D[0, 9] = -0.871391583777973


_dop853_D[0, 10] = 2.2404374302607883


_dop853_D[0, 11] = 0.6315787787694688


_dop853_D[0, 12] = -0.08899033645133331


_dop853_D[0, 13] = 18.148505520854727


_dop853_D[0, 14] = -9.194632392478356


_dop853_D[0, 15] = -4.436036387594894


_dop853_D[1, 0] = 10.427508642579134


_dop853_D[1, 5] = 242.28349177525817


_dop853_D[1, 6] = 165.20045171727028


_dop853_D[1, 7] = -374.5467547226902


_dop853_D[1, 8] = -22.113666853125306


_dop853_D[1, 9] = 7.733432668472264


_dop853_D[1, 10] = -30.674084731089398


_dop853_D[1, 11] = -9.332130526430229


_dop853_D[1, 12] = 15.697238121770845


_dop853_D[1, 13] = -31.139403219565178


_dop853_D[1, 14] = -9.35292435884448


_dop853_D[1, 15] = 35.81684148639408


_dop853_D[2, 0] = 19.985053242002433


_dop853_D[2, 5] = -387.0373087493518


_dop853_D[2, 6] = -189.17813819516758


_dop853_D[2, 7] = 527.8081592054236


_dop853_D[2, 8] = -11.57390253995963


_dop853_D[2, 9] = 6.8812326946963


_dop853_D[2, 10] = -1.0006050966910838


_dop853_D[2, 11] = 0.7777137798053443


_dop853_D[2, 12] = -2.778205752353508


_dop853_D[2, 13] = -60.19669523126412


_dop853_D[2, 14] = 84.32040550667716


_dop853_D[2, 15] = 11.99229113618279


_dop853_D[3, 0] = -25.69393346270375


_dop853_D[3, 5] = -154.18974869023643


_dop853_D[3, 6] = -231.5293791760455


_dop853_D[3, 7] = 357.6391179106141


_dop853_D[3, 8] = 93.40532418362432


_dop853_D[3, 9] = -37.45832313645163


_dop853_D[3, 10] = 104.0996495089623


_dop853_D[3, 11] = 29.8402934266605


_dop853_D[3, 12] = -43.53345659001114


_dop853_D[3, 13] = 96.32455395918828


_dop853_D[3, 14] = -39.17726167561544


_dop853_D[3, 15] = -149.72683625798564


SAFETY = 0.9


MIN_FACTOR = 0.2


MAX_FACTOR = 10


def rk_step(fun, t, y, f, h, A, B, C, K):
    K[0] = f
    for s, (a, c) in enumerate(zip(A[1:], C[1:]), start=1):
        dy = np.dot(K[:s].T, a[:s]) * h
        K[s] = fun(t + c * h, y + dy)
    y_new = y + h * np.dot(K[:-1].T, B)
    f_new = fun(t + h, y_new)
    K[-1] = f_new
    return (y_new, f_new)


class RungeKutta(OdeSolver):
    C = NotImplemented
    A = NotImplemented
    B = NotImplemented
    E = NotImplemented
    P = NotImplemented
    order = NotImplemented
    error_estimator_order = NotImplemented
    n_stages = NotImplemented

    def __init__(self, fun, t0, y0, t_bound, max_step=np.inf, rtol=0.001, atol=1e-06, vectorized=False, first_step=None, **extraneous):
        warn_extraneous(extraneous)
        super().__init__(fun, t0, y0, t_bound, vectorized, support_complex=True)
        self.y_old = None
        self.max_step = validate_max_step(max_step)
        self.rtol, self.atol = validate_tol(rtol, atol, self.n)
        self.f = self.fun(self.t, self.y)
        if first_step is None:
            self.h_abs = select_initial_step(self.fun, self.t, self.y, t_bound, max_step, self.f, self.direction, self.error_estimator_order, self.rtol, self.atol)
        else:
            self.h_abs = validate_first_step(first_step, t0, t_bound)
        self.K = np.empty((self.n_stages + 1, self.n), dtype=self.y.dtype)
        self.error_exponent = -1 / (self.error_estimator_order + 1)
        self.h_previous = None

    def _estimate_error(self, K, h):
        return np.dot(K.T, self.E) * h

    def _estimate_error_norm(self, K, h, scale):
        return norm(self._estimate_error(K, h) / scale)

    def _step_impl(self):
        t = self.t
        y = self.y
        max_step = self.max_step
        rtol = self.rtol
        atol = self.atol
        min_step = 10 * np.abs(np.nextafter(t, self.direction * np.inf) - t)
        if self.h_abs > max_step:
            h_abs = max_step
        elif self.h_abs < min_step:
            h_abs = min_step
        else:
            h_abs = self.h_abs
        step_accepted = False
        step_rejected = False
        while not step_accepted:
            if h_abs < min_step:
                return (False, self.TOO_SMALL_STEP)
            h = h_abs * self.direction
            t_new = t + h
            if self.direction * (t_new - self.t_bound) > 0:
                t_new = self.t_bound
            h = t_new - t
            h_abs = np.abs(h)
            y_new, f_new = rk_step(self.fun, t, y, self.f, h, self.A, self.B, self.C, self.K)
            scale = atol + np.maximum(np.abs(y), np.abs(y_new)) * rtol
            error_norm = self._estimate_error_norm(self.K, h, scale)
            if error_norm < 1:
                if error_norm == 0:
                    factor = MAX_FACTOR
                else:
                    factor = min(MAX_FACTOR, SAFETY * error_norm ** self.error_exponent)
                if step_rejected:
                    factor = min(1, factor)
                h_abs *= factor
                step_accepted = True
            else:
                h_abs *= max(MIN_FACTOR, SAFETY * error_norm ** self.error_exponent)
                step_rejected = True
        self.h_previous = h
        self.y_old = y
        self.t = t_new
        self.y = y_new
        self.h_abs = h_abs
        self.f = f_new
        return (True, None)

    def _dense_output_impl(self):
        Q = self.K.T.dot(self.P)
        return RkDenseOutput(self.t_old, self.t, self.y_old, Q)


class RK23(RungeKutta):
    order = 3
    error_estimator_order = 2
    n_stages = 3
    C = np.array([0, 1 / 2, 3 / 4])
    A = np.array([[0, 0, 0], [1 / 2, 0, 0], [0, 3 / 4, 0]])
    B = np.array([2 / 9, 1 / 3, 4 / 9])
    E = np.array([5 / 72, -1 / 12, -1 / 9, 1 / 8])
    P = np.array([[1, -4 / 3, 5 / 9], [0, 1, -2 / 3], [0, 4 / 3, -8 / 9], [0, -1, 1]])


class RK45(RungeKutta):
    order = 5
    error_estimator_order = 4
    n_stages = 6
    C = np.array([0, 1 / 5, 3 / 10, 4 / 5, 8 / 9, 1])
    A = np.array([[0, 0, 0, 0, 0], [1 / 5, 0, 0, 0, 0], [3 / 40, 9 / 40, 0, 0, 0], [44 / 45, -56 / 15, 32 / 9, 0, 0], [19372 / 6561, -25360 / 2187, 64448 / 6561, -212 / 729, 0], [9017 / 3168, -355 / 33, 46732 / 5247, 49 / 176, -5103 / 18656]])
    B = np.array([35 / 384, 0, 500 / 1113, 125 / 192, -2187 / 6784, 11 / 84])
    E = np.array([-71 / 57600, 0, 71 / 16695, -71 / 1920, 17253 / 339200, -22 / 525, 1 / 40])
    P = np.array([[1, -8048581381 / 2820520608, 8663915743 / 2820520608, -12715105075 / 11282082432], [0, 0, 0, 0], [0, 131558114200 / 32700410799, -68118460800 / 10900136933, 87487479700 / 32700410799], [0, -1754552775 / 470086768, 14199869525 / 1410260304, -10690763975 / 1880347072], [0, 127303824393 / 49829197408, -318862633887 / 49829197408, 701980252875 / 199316789632], [0, -282668133 / 205662961, 2019193451 / 616988883, -1453857185 / 822651844], [0, 40617522 / 29380423, -110615467 / 29380423, 69997945 / 29380423]])


class DOP853(RungeKutta):
    n_stages = _dop853_N_STAGES
    order = 8
    error_estimator_order = 7
    A = _dop853_A[:n_stages, :n_stages]
    B = _dop853_B
    C = _dop853_C[:n_stages]
    E3 = _dop853_E3
    E5 = _dop853_E5
    D = _dop853_D
    A_EXTRA = _dop853_A[n_stages + 1:]
    C_EXTRA = _dop853_C[n_stages + 1:]

    def __init__(self, fun, t0, y0, t_bound, max_step=np.inf, rtol=0.001, atol=1e-06, vectorized=False, first_step=None, **extraneous):
        super().__init__(fun, t0, y0, t_bound, max_step, rtol, atol, vectorized, first_step, **extraneous)
        self.K_extended = np.empty((_dop853_N_STAGES_EXTENDED, self.n), dtype=self.y.dtype)
        self.K = self.K_extended[:self.n_stages + 1]

    def _estimate_error(self, K, h):
        err5 = np.dot(K.T, self.E5)
        err3 = np.dot(K.T, self.E3)
        denom = np.hypot(np.abs(err5), 0.1 * np.abs(err3))
        correction_factor = np.ones_like(err5)
        mask = denom > 0
        correction_factor[mask] = np.abs(err5[mask]) / denom[mask]
        return h * err5 * correction_factor

    def _estimate_error_norm(self, K, h, scale):
        err5 = np.dot(K.T, self.E5) / scale
        err3 = np.dot(K.T, self.E3) / scale
        err5_norm_2 = np.linalg.norm(err5) ** 2
        err3_norm_2 = np.linalg.norm(err3) ** 2
        if err5_norm_2 == 0 and err3_norm_2 == 0:
            return 0.0
        denom = err5_norm_2 + 0.01 * err3_norm_2
        return np.abs(h) * err5_norm_2 / np.sqrt(denom * len(scale))

    def _dense_output_impl(self):
        K = self.K_extended
        h = self.h_previous
        for s, (a, c) in enumerate(zip(self.A_EXTRA, self.C_EXTRA), start=self.n_stages + 1):
            dy = np.dot(K[:s].T, a[:s]) * h
            K[s] = self.fun(self.t_old + c * h, self.y_old + dy)
        F = np.empty((_dop853_INTERPOLATOR_POWER, self.n), dtype=self.y_old.dtype)
        f_old = K[0]
        delta_y = self.y - self.y_old
        F[0] = delta_y
        F[1] = h * f_old - delta_y
        F[2] = 2 * delta_y - h * (self.f + f_old)
        F[3:] = h * np.dot(self.D, K)
        return Dop853DenseOutput(self.t_old, self.t, self.y_old, F)


class RkDenseOutput(DenseOutput):

    def __init__(self, t_old, t, y_old, Q):
        super().__init__(t_old, t)
        self.h = t - t_old
        self.Q = Q
        self.order = Q.shape[1] - 1
        self.y_old = y_old

    def _call_impl(self, t):
        x = (t - self.t_old) / self.h
        if t.ndim == 0:
            p = np.tile(x, self.order + 1)
            p = np.cumprod(p)
        else:
            p = np.tile(x, (self.order + 1, 1))
            p = np.cumprod(p, axis=0)
        y = self.h * np.dot(self.Q, p)
        if y.ndim == 2:
            y += self.y_old[:, None]
        else:
            y += self.y_old
        return y


class Dop853DenseOutput(DenseOutput):

    def __init__(self, t_old, t, y_old, F):
        super().__init__(t_old, t)
        self.h = t - t_old
        self.F = F
        self.y_old = y_old

    def _call_impl(self, t):
        x = (t - self.t_old) / self.h
        if t.ndim == 0:
            y = np.zeros_like(self.y_old)
        else:
            x = x[:, None]
            y = np.zeros((len(x), len(self.y_old)), dtype=self.y_old.dtype)
        for i, f in enumerate(reversed(self.F)):
            y += f
            if i % 2 == 0:
                y *= x
            else:
                y *= 1 - x
        y += self.y_old
        return y.T


_radau_S6 = 6 ** 0.5


_radau_C = np.array([(4 - _radau_S6) / 10, (4 + _radau_S6) / 10, 1])


_radau_E = np.array([-13 - 7 * _radau_S6, -13 + 7 * _radau_S6, -1]) / 3


_radau_MU_REAL = 3 + 3 ** (2 / 3) - 3 ** (1 / 3)


_radau_MU_COMPLEX = 3 + 0.5 * (3 ** (1 / 3) - 3 ** (2 / 3)) - 0.5j * (3 ** (5 / 6) + 3 ** (7 / 6))


_radau_T = np.array([[0.09443876248897524, -0.1412552950209542, 0.03002919410514742], [0.2502131229653333, 0.20412935229379994, -0.3829421127572619], [1, 1, 0]])


_radau_TI = np.array([[4.178718591551904, 0.32768282076106237, 0.5233764454994495], [-4.178718591551904, -0.32768282076106237, 0.47662355450055044], [0.5028726349457868, -2.571926949855605, 0.5960392048282249]])


_radau_TI_REAL = _radau_TI[0]


_radau_TI_COMPLEX = _radau_TI[1] + 1j * _radau_TI[2]


_radau_P = np.array([[13 / 3 + 7 * _radau_S6 / 3, -23 / 3 - 22 * _radau_S6 / 3, 10 / 3 + 5 * _radau_S6], [13 / 3 - 7 * _radau_S6 / 3, -23 / 3 + 22 * _radau_S6 / 3, 10 / 3 - 5 * _radau_S6], [1 / 3, -8 / 3, 10 / 3]])


_radau_NEWTON_MAXITER = 6


_radau_MIN_FACTOR = 0.2


_radau_MAX_FACTOR = 10


def solve_collocation_system(fun, t, y, h, Z0, scale, tol, LU_real, LU_complex, solve_lu):
    n = y.shape[0]
    M_real = _radau_MU_REAL / h
    M_complex = _radau_MU_COMPLEX / h
    W = _radau_TI.dot(Z0)
    Z = Z0
    F = np.empty((3, n))
    ch = h * _radau_C
    dW_norm_old = None
    dW = np.empty_like(W)
    converged = False
    rate = None
    for k in range(_radau_NEWTON_MAXITER):
        for i in range(3):
            F[i] = fun(t + ch[i], y + Z[i])
        if not np.all(np.isfinite(F)):
            break
        f_real = F.T.dot(_radau_TI_REAL) - M_real * W[0]
        f_complex = F.T.dot(_radau_TI_COMPLEX) - M_complex * (W[1] + 1j * W[2])
        dW_real = solve_lu(LU_real, f_real)
        dW_complex = solve_lu(LU_complex, f_complex)
        dW[0] = dW_real
        dW[1] = dW_complex.real
        dW[2] = dW_complex.imag
        dW_norm = norm(dW / scale)
        if dW_norm_old is not None:
            rate = dW_norm / dW_norm_old
        if rate is not None and (rate >= 1 or rate ** (_radau_NEWTON_MAXITER - k) / (1 - rate) * dW_norm > tol):
            break
        W += dW
        Z = _radau_T.dot(W)
        if dW_norm == 0 or (rate is not None and rate / (1 - rate) * dW_norm < tol):
            converged = True
            break
        dW_norm_old = dW_norm
    return (converged, k + 1, Z, rate)


def predict_factor(h_abs, h_abs_old, error_norm, error_norm_old):
    if error_norm_old is None or h_abs_old is None or error_norm == 0:
        multiplier = 1
    else:
        multiplier = h_abs / h_abs_old * (error_norm_old / error_norm) ** 0.25
    with np.errstate(divide='ignore'):
        factor = min(1, multiplier) * error_norm ** (-0.25)
    return factor


class Radau(OdeSolver):

    def __init__(self, fun, t0, y0, t_bound, max_step=np.inf, rtol=0.001, atol=1e-06, jac=None, jac_sparsity=None, vectorized=False, first_step=None, **extraneous):
        warn_extraneous(extraneous)
        super().__init__(fun, t0, y0, t_bound, vectorized)
        self.y_old = None
        self.max_step = validate_max_step(max_step)
        self.rtol, self.atol = validate_tol(rtol, atol, self.n)
        self.f = self.fun(self.t, self.y)
        if first_step is None:
            self.h_abs = select_initial_step(self.fun, self.t, self.y, t_bound, max_step, self.f, self.direction, 3, self.rtol, self.atol)
        else:
            self.h_abs = validate_first_step(first_step, t0, t_bound)
        self.h_abs_old = None
        self.error_norm_old = None
        self.newton_tol = max(10 * EPS / rtol, min(0.03, rtol ** 0.5))
        self.sol = None
        self.jac_factor = None
        self.jac, self.J = self._validate_jac(jac, jac_sparsity)
        if issparse(self.J):

            def lu(A):
                self.nlu += 1
                return splu(A)

            def solve_lu(LU, b):
                return LU.solve(b)
            I = self.J.__class__(eye_array(self.n)).tocsc()
        else:

            def lu(A):
                self.nlu += 1
                return lu_factor(A, overwrite_a=True)

            def solve_lu(LU, b):
                return lu_solve(LU, b, overwrite_b=True)
            I = np.identity(self.n)
        self.lu = lu
        self.solve_lu = solve_lu
        self.I = I
        self.current_jac = True
        self.LU_real = None
        self.LU_complex = None
        self.Z = None

    def _validate_jac(self, jac, sparsity):
        t0 = self.t
        y0 = self.y
        if jac is None:
            if sparsity is not None:
                if issparse(sparsity):
                    sparsity = sparsity.tocsc()
                    indices, indptr = safely_cast_index_arrays(sparsity)
                    sparsity.indices, sparsity.indptr = (indices, indptr)
                groups = group_columns(sparsity)
                sparsity = (sparsity, groups)

            def jac_wrapped(t, y, f):
                self.njev += 1
                J, self.jac_factor = num_jac(self.fun_vectorized, t, y, f, self.atol, self.jac_factor, sparsity)
                return J
            J = jac_wrapped(t0, y0, self.f)
        elif callable(jac):
            J = jac(t0, y0)
            self.njev = 1
            if issparse(J):
                J = J.tocsc()
                csc_constructor = J.__class__

                def jac_wrapped(t, y, _=None):
                    self.njev += 1
                    return csc_constructor(jac(t, y), dtype=float)
            else:
                J = np.asarray(J, dtype=float)

                def jac_wrapped(t, y, _=None):
                    self.njev += 1
                    return np.asarray(jac(t, y), dtype=float)
            if J.shape != (self.n, self.n):
                raise ValueError(f'`jac` is expected to have shape {(self.n, self.n)}, but actually has {J.shape}.')
        else:
            if issparse(jac):
                J = jac.tocsc()
            else:
                J = np.asarray(jac, dtype=float)
            if J.shape != (self.n, self.n):
                raise ValueError(f'`jac` is expected to have shape {(self.n, self.n)}, but actually has {J.shape}.')
            jac_wrapped = None
        return (jac_wrapped, J)

    def _step_impl(self):
        t = self.t
        y = self.y
        f = self.f
        max_step = self.max_step
        atol = self.atol
        rtol = self.rtol
        min_step = 10 * np.abs(np.nextafter(t, self.direction * np.inf) - t)
        if self.h_abs > max_step:
            h_abs = max_step
            h_abs_old = None
            error_norm_old = None
        elif self.h_abs < min_step:
            h_abs = min_step
            h_abs_old = None
            error_norm_old = None
        else:
            h_abs = self.h_abs
            h_abs_old = self.h_abs_old
            error_norm_old = self.error_norm_old
        J = self.J
        LU_real = self.LU_real
        LU_complex = self.LU_complex
        current_jac = self.current_jac
        jac = self.jac
        rejected = False
        step_accepted = False
        message = None
        while not step_accepted:
            if h_abs < min_step:
                return (False, self.TOO_SMALL_STEP)
            h = h_abs * self.direction
            t_new = t + h
            if self.direction * (t_new - self.t_bound) > 0:
                t_new = self.t_bound
            h = t_new - t
            h_abs = np.abs(h)
            if self.sol is None:
                Z0 = np.zeros((3, y.shape[0]))
            else:
                Z0 = self.sol(t + h * _radau_C).T - y
            scale = atol + np.abs(y) * rtol
            converged = False
            while not converged:
                if LU_real is None or LU_complex is None:
                    LU_real = self.lu(_radau_MU_REAL / h * self.I - J)
                    LU_complex = self.lu(_radau_MU_COMPLEX / h * self.I - J)
                converged, n_iter, Z, rate = solve_collocation_system(self.fun, t, y, h, Z0, scale, self.newton_tol, LU_real, LU_complex, self.solve_lu)
                if not converged:
                    if current_jac:
                        break
                    J = self.jac(t, y, f)
                    current_jac = True
                    LU_real = None
                    LU_complex = None
            if not converged:
                h_abs *= 0.5
                LU_real = None
                LU_complex = None
                continue
            y_new = y + Z[-1]
            ZE = Z.T.dot(_radau_E) / h
            error = self.solve_lu(LU_real, f + ZE)
            scale = atol + np.maximum(np.abs(y), np.abs(y_new)) * rtol
            error_norm = norm(error / scale)
            safety = 0.9 * (2 * _radau_NEWTON_MAXITER + 1) / (2 * _radau_NEWTON_MAXITER + n_iter)
            if rejected and error_norm > 1:
                error = self.solve_lu(LU_real, self.fun(t, y + error) + ZE)
                error_norm = norm(error / scale)
            if error_norm > 1:
                factor = predict_factor(h_abs, h_abs_old, error_norm, error_norm_old)
                h_abs *= max(_radau_MIN_FACTOR, safety * factor)
                LU_real = None
                LU_complex = None
                rejected = True
            else:
                step_accepted = True
        recompute_jac = jac is not None and n_iter > 2 and (rate > 0.001)
        factor = predict_factor(h_abs, h_abs_old, error_norm, error_norm_old)
        factor = min(_radau_MAX_FACTOR, safety * factor)
        if not recompute_jac and factor < 1.2:
            factor = 1
        else:
            LU_real = None
            LU_complex = None
        f_new = self.fun(t_new, y_new)
        if recompute_jac:
            J = jac(t_new, y_new, f_new)
            current_jac = True
        elif jac is not None:
            current_jac = False
        self.h_abs_old = self.h_abs
        self.error_norm_old = error_norm
        self.h_abs = h_abs * factor
        self.y_old = y
        self.t = t_new
        self.y = y_new
        self.f = f_new
        self.Z = Z
        self.LU_real = LU_real
        self.LU_complex = LU_complex
        self.current_jac = current_jac
        self.J = J
        self.t_old = t
        self.sol = self._compute_dense_output()
        return (step_accepted, message)

    def _compute_dense_output(self):
        Q = np.dot(self.Z.T, _radau_P)
        return RadauDenseOutput(self.t_old, self.t, self.y_old, Q)

    def _dense_output_impl(self):
        return self.sol


class RadauDenseOutput(DenseOutput):

    def __init__(self, t_old, t, y_old, Q):
        super().__init__(t_old, t)
        self.h = t - t_old
        self.Q = Q
        self.order = Q.shape[1] - 1
        self.y_old = y_old

    def _call_impl(self, t):
        x = (t - self.t_old) / self.h
        if t.ndim == 0:
            p = np.tile(x, self.order + 1)
            p = np.cumprod(p)
        else:
            p = np.tile(x, (self.order + 1, 1))
            p = np.cumprod(p, axis=0)
        y = np.dot(self.Q, p)
        if y.ndim == 2:
            y += self.y_old[:, None]
        else:
            y += self.y_old
        return y


_bdf_MAX_ORDER = 5


_bdf_NEWTON_MAXITER = 4


_bdf_MIN_FACTOR = 0.2


_bdf_MAX_FACTOR = 10


def compute_R(order, factor):
    I = np.arange(1, order + 1)[:, None]
    J = np.arange(1, order + 1)
    M = np.zeros((order + 1, order + 1))
    M[1:, 1:] = (I - 1 - factor * J) / I
    M[0] = 1
    return np.cumprod(M, axis=0)


def change_D(D, order, factor):
    R = compute_R(order, factor)
    U = compute_R(order, 1)
    RU = R.dot(U)
    D[:order + 1] = np.dot(RU.T, D[:order + 1])


def solve_bdf_system(fun, t_new, y_predict, c, psi, LU, solve_lu, scale, tol):
    d = 0
    y = y_predict.copy()
    dy_norm_old = None
    converged = False
    for k in range(_bdf_NEWTON_MAXITER):
        f = fun(t_new, y)
        if not np.all(np.isfinite(f)):
            break
        dy = solve_lu(LU, c * f - psi - d)
        dy_norm = norm(dy / scale)
        if dy_norm_old is None:
            rate = None
        else:
            rate = dy_norm / dy_norm_old
        if rate is not None and (rate >= 1 or rate ** (_bdf_NEWTON_MAXITER - k) / (1 - rate) * dy_norm > tol):
            break
        y += dy
        d += dy
        if dy_norm == 0 or (rate is not None and rate / (1 - rate) * dy_norm < tol):
            converged = True
            break
        dy_norm_old = dy_norm
    return (converged, k + 1, y, d)


class BDF(OdeSolver):

    def __init__(self, fun, t0, y0, t_bound, max_step=np.inf, rtol=0.001, atol=1e-06, jac=None, jac_sparsity=None, vectorized=False, first_step=None, **extraneous):
        warn_extraneous(extraneous)
        super().__init__(fun, t0, y0, t_bound, vectorized, support_complex=True)
        self.max_step = validate_max_step(max_step)
        self.rtol, self.atol = validate_tol(rtol, atol, self.n)
        f = self.fun(self.t, self.y)
        if first_step is None:
            self.h_abs = select_initial_step(self.fun, self.t, self.y, t_bound, max_step, f, self.direction, 1, self.rtol, self.atol)
        else:
            self.h_abs = validate_first_step(first_step, t0, t_bound)
        self.h_abs_old = None
        self.error_norm_old = None
        self.newton_tol = max(10 * EPS / rtol, min(0.03, rtol ** 0.5))
        self.jac_factor = None
        self.jac, self.J = self._validate_jac(jac, jac_sparsity)
        if issparse(self.J):

            def lu(A):
                self.nlu += 1
                return splu(A)

            def solve_lu(LU, b):
                return LU.solve(b)
            I = eye_array(self.n, format='csc', dtype=self.y.dtype)
        else:

            def lu(A):
                self.nlu += 1
                return lu_factor(A, overwrite_a=True)

            def solve_lu(LU, b):
                return lu_solve(LU, b, overwrite_b=True)
            I = np.identity(self.n, dtype=self.y.dtype)
        self.lu = lu
        self.solve_lu = solve_lu
        self.I = I
        kappa = np.array([0, -0.185, -1 / 9, -0.0823, -0.0415, 0])
        self.gamma = np.hstack((0, np.cumsum(1 / np.arange(1, _bdf_MAX_ORDER + 1))))
        self.alpha = (1 - kappa) * self.gamma
        self.error_const = kappa * self.gamma + 1 / np.arange(1, _bdf_MAX_ORDER + 2)
        D = np.empty((_bdf_MAX_ORDER + 3, self.n), dtype=self.y.dtype)
        D[0] = self.y
        D[1] = f * self.h_abs * self.direction
        self.D = D
        self.order = 1
        self.n_equal_steps = 0
        self.LU = None

    def _validate_jac(self, jac, sparsity):
        t0 = self.t
        y0 = self.y
        if jac is None:
            if sparsity is not None:
                if issparse(sparsity):
                    sparsity = sparsity.tocsc()
                    indices, indptr = safely_cast_index_arrays(sparsity)
                    sparsity.indices, sparsity.indptr = (indices, indptr)
                groups = group_columns(sparsity)
                sparsity = (sparsity, groups)

            def jac_wrapped(t, y):
                self.njev += 1
                f = self.fun_single(t, y)
                J, self.jac_factor = num_jac(self.fun_vectorized, t, y, f, self.atol, self.jac_factor, sparsity)
                return J
            J = jac_wrapped(t0, y0)
        elif callable(jac):
            J = jac(t0, y0)
            self.njev += 1
            if issparse(J):
                J = J.tocsc().astype(y0.dtype, copy=False)
                csc_constructor = J.__class__

                def jac_wrapped(t, y):
                    self.njev += 1
                    return csc_constructor(jac(t, y), dtype=y0.dtype)
            else:
                J = np.asarray(J, dtype=y0.dtype)

                def jac_wrapped(t, y):
                    self.njev += 1
                    return np.asarray(jac(t, y), dtype=y0.dtype)
            if J.shape != (self.n, self.n):
                raise ValueError(f'`jac` is expected to have shape {(self.n, self.n)}, but actually has {J.shape}.')
        else:
            if issparse(jac):
                J = jac.tocsc().astype(y0.dtype, copy=False)
            else:
                J = np.asarray(jac, dtype=y0.dtype)
            if J.shape != (self.n, self.n):
                raise ValueError(f'`jac` is expected to have shape {(self.n, self.n)}, but actually has {J.shape}.')
            jac_wrapped = None
        return (jac_wrapped, J)

    def _step_impl(self):
        t = self.t
        D = self.D
        max_step = self.max_step
        min_step = 10 * np.abs(np.nextafter(t, self.direction * np.inf) - t)
        if self.h_abs > max_step:
            h_abs = max_step
            change_D(D, self.order, max_step / self.h_abs)
            self.n_equal_steps = 0
        elif self.h_abs < min_step:
            h_abs = min_step
            change_D(D, self.order, min_step / self.h_abs)
            self.n_equal_steps = 0
        else:
            h_abs = self.h_abs
        atol = self.atol
        rtol = self.rtol
        order = self.order
        alpha = self.alpha
        gamma = self.gamma
        error_const = self.error_const
        J = self.J
        LU = self.LU
        current_jac = self.jac is None
        step_accepted = False
        while not step_accepted:
            if h_abs < min_step:
                return (False, self.TOO_SMALL_STEP)
            h = h_abs * self.direction
            t_new = t + h
            if self.direction * (t_new - self.t_bound) > 0:
                t_new = self.t_bound
                change_D(D, order, np.abs(t_new - t) / h_abs)
                self.n_equal_steps = 0
                LU = None
            h = t_new - t
            h_abs = np.abs(h)
            y_predict = np.sum(D[:order + 1], axis=0)
            scale = atol + rtol * np.abs(y_predict)
            psi = np.dot(D[1:order + 1].T, gamma[1:order + 1]) / alpha[order]
            converged = False
            c = h / alpha[order]
            while not converged:
                if LU is None:
                    LU = self.lu(self.I - c * J)
                converged, n_iter, y_new, d = solve_bdf_system(self.fun, t_new, y_predict, c, psi, LU, self.solve_lu, scale, self.newton_tol)
                if not converged:
                    if current_jac:
                        break
                    J = self.jac(t_new, y_predict)
                    LU = None
                    current_jac = True
            if not converged:
                factor = 0.5
                h_abs *= factor
                change_D(D, order, factor)
                self.n_equal_steps = 0
                LU = None
                continue
            safety = 0.9 * (2 * _bdf_NEWTON_MAXITER + 1) / (2 * _bdf_NEWTON_MAXITER + n_iter)
            scale = atol + rtol * np.abs(y_new)
            error = error_const[order] * d
            error_norm = norm(error / scale)
            if error_norm > 1:
                factor = max(_bdf_MIN_FACTOR, safety * error_norm ** (-1 / (order + 1)))
                h_abs *= factor
                change_D(D, order, factor)
                self.n_equal_steps = 0
            else:
                step_accepted = True
        self.n_equal_steps += 1
        self.t = t_new
        self.y = y_new
        self.h_abs = h_abs
        self.J = J
        self.LU = LU
        D[order + 2] = d - D[order + 1]
        D[order + 1] = d
        for i in reversed(range(order + 1)):
            D[i] += D[i + 1]
        if self.n_equal_steps < order + 1:
            return (True, None)
        if order > 1:
            error_m = error_const[order - 1] * D[order]
            error_m_norm = norm(error_m / scale)
        else:
            error_m_norm = np.inf
        if order < _bdf_MAX_ORDER:
            error_p = error_const[order + 1] * D[order + 2]
            error_p_norm = norm(error_p / scale)
        else:
            error_p_norm = np.inf
        error_norms = np.array([error_m_norm, error_norm, error_p_norm])
        with np.errstate(divide='ignore'):
            factors = error_norms ** (-1 / np.arange(order, order + 3))
        delta_order = np.argmax(factors) - 1
        order += delta_order
        self.order = order
        factor = min(_bdf_MAX_FACTOR, safety * np.max(factors))
        self.h_abs *= factor
        change_D(D, order, factor)
        self.n_equal_steps = 0
        self.LU = None
        return (True, None)

    def _dense_output_impl(self):
        return BdfDenseOutput(self.t_old, self.t, self.h_abs * self.direction, self.order, self.D[:self.order + 1].copy())


class BdfDenseOutput(DenseOutput):

    def __init__(self, t_old, t, h, order, D):
        super().__init__(t_old, t)
        self.order = order
        self.t_shift = self.t - h * np.arange(self.order)
        self.denom = h * (1 + np.arange(self.order))
        self.D = D

    def _call_impl(self, t):
        if t.ndim == 0:
            x = (t - self.t_shift) / self.denom
            p = np.cumprod(x)
        else:
            x = (t - self.t_shift[:, None]) / self.denom[:, None]
            p = np.cumprod(x, axis=0)
        y = np.dot(self.D[1:].T, p)
        if y.ndim == 1:
            y += self.D[0]
        else:
            y += self.D[0, :, None]
        return y


class LSODA(OdeSolver):

    def __init__(self, fun, t0, y0, t_bound, first_step=None, min_step=0.0, max_step=np.inf, rtol=0.001, atol=1e-06, jac=None, lband=None, uband=None, vectorized=False, **extraneous):
        warn_extraneous(extraneous)
        super().__init__(fun, t0, y0, t_bound, vectorized)
        if first_step is None:
            first_step = 0
        else:
            first_step = validate_first_step(first_step, t0, t_bound)
        first_step *= self.direction
        if max_step == np.inf:
            max_step = 0
        elif max_step <= 0:
            raise ValueError('`max_step` must be positive.')
        if min_step < 0:
            raise ValueError('`min_step` must be nonnegative.')
        rtol, atol = validate_tol(rtol, atol, self.n)
        solver = ode(self.fun, jac)
        solver.set_integrator('lsoda', rtol=rtol, atol=atol, max_step=max_step, min_step=min_step, first_step=first_step, lband=lband, uband=uband)
        solver.set_initial_value(y0, t0)
        solver._integrator.rwork[0] = self.t_bound
        solver._integrator.call_args[4] = solver._integrator.rwork
        self._lsoda_solver = solver

    def _step_impl(self):
        solver = self._lsoda_solver
        integrator = solver._integrator
        itask = integrator.call_args[2]
        integrator.call_args[2] = 5
        solver._y, solver.t = integrator.run(solver.f, solver.jac or (lambda: None), solver._y, solver.t, self.t_bound, solver.f_params, solver.jac_params)
        integrator.call_args[2] = itask
        if solver.successful():
            self.t = solver.t
            self.y = solver._y.copy()
            self.njev = integrator.iwork[12]
            self.nlu = integrator.iwork[12]
            return (True, None)
        else:
            return (False, 'Unexpected istate in LSODA.')

    def _dense_output_impl(self):
        iwork = self._lsoda_solver._integrator.iwork
        rwork = self._lsoda_solver._integrator.rwork
        order = iwork[13]
        h = rwork[11]
        yh = np.reshape(rwork[20:20 + (order + 1) * self.n], (self.n, order + 1), order='F').copy()
        if iwork[14] < order:
            yh[:, -1] *= (h / rwork[10]) ** order
        return LsodaDenseOutput(self.t_old, self.t, h, order, yh)


class LsodaDenseOutput(DenseOutput):

    def __init__(self, t_old, t, h, order, yh):
        super().__init__(t_old, t)
        self.h = h
        self.yh = yh
        self.p = np.arange(order + 1)

    def _call_impl(self, t):
        if t.ndim == 0:
            x = ((t - self.t) / self.h) ** self.p
        else:
            x = ((t - self.t) / self.h) ** self.p[:, None]
        return np.dot(self.yh, x)


METHODS = {'RK23': RK23, 'RK45': RK45, 'DOP853': DOP853, 'Radau': Radau, 'BDF': BDF, 'LSODA': LSODA}


MESSAGES = {0: 'The solver successfully reached the end of the integration interval.', 1: 'A termination event occurred.'}


class OdeResult(OptimizeResult):
    pass


def prepare_events(events):
    if callable(events):
        events = (events,)
    max_events = np.empty(len(events))
    direction = np.empty(len(events))
    for i, event in enumerate(events):
        terminal = getattr(event, 'terminal', None)
        direction[i] = getattr(event, 'direction', 0)
        message = 'The `terminal` attribute of each event must be a boolean or positive integer.'
        if terminal is None or terminal == 0:
            max_events[i] = np.inf
        elif int(terminal) == terminal and terminal > 0:
            max_events[i] = terminal
        else:
            raise ValueError(message)
    return (events, max_events, direction)


def solve_event_equation(event, sol, t_old, t):
    return brentq(lambda t: event(t, sol(t)), t_old, t, xtol=4 * EPS, rtol=4 * EPS)


def handle_events(sol, events, active_events, event_count, max_events, t_old, t):
    roots = [solve_event_equation(events[event_index], sol, t_old, t) for event_index in active_events]
    roots = np.asarray(roots)
    if np.any(event_count[active_events] >= max_events[active_events]):
        if t > t_old:
            order = np.argsort(roots)
        else:
            order = np.argsort(-roots)
        active_events = active_events[order]
        roots = roots[order]
        t = np.nonzero(event_count[active_events] >= max_events[active_events])[0][0]
        active_events = active_events[:t + 1]
        roots = roots[:t + 1]
        terminate = True
    else:
        terminate = False
    return (active_events, roots, terminate)


def find_active_events(g, g_new, direction):
    g, g_new = (np.asarray(g), np.asarray(g_new))
    up = (g <= 0) & (g_new >= 0)
    down = (g >= 0) & (g_new <= 0)
    either = up | down
    mask = up & (direction > 0) | down & (direction < 0) | either & (direction == 0)
    return np.nonzero(mask)[0]


def solve_ivp(fun, t_span, y0, method='RK45', t_eval=None, dense_output=False, events=None, vectorized=False, args=None, **options):
    if method not in METHODS and (not (inspect.isclass(method) and issubclass(method, OdeSolver))):
        raise ValueError(f'`method` must be one of {METHODS} or OdeSolver class.')
    t0, tf = map(float, t_span)
    if args is not None:
        try:
            _ = [*args]
        except TypeError as exp:
            suggestion_tuple = f"Supplied 'args' cannot be unpacked. Please supply `args` as a tuple (e.g. `args=({args},)`)"
            raise TypeError(suggestion_tuple) from exp

        def fun(t, x, fun=fun):
            return fun(t, x, *args)
        jac = options.get('jac')
        if callable(jac):
            options['jac'] = lambda t, x: jac(t, x, *args)
    if t_eval is not None:
        t_eval = np.asarray(t_eval)
        if t_eval.ndim != 1:
            raise ValueError('`t_eval` must be 1-dimensional.')
        if np.any(t_eval < min(t0, tf)) or np.any(t_eval > max(t0, tf)):
            raise ValueError('Values in `t_eval` are not within `t_span`.')
        d = np.diff(t_eval)
        if tf > t0 and np.any(d <= 0) or (tf < t0 and np.any(d >= 0)):
            raise ValueError('Values in `t_eval` are not properly sorted.')
        if tf > t0:
            t_eval_i = 0
        else:
            t_eval = t_eval[::-1]
            t_eval_i = t_eval.shape[0]
    if method in METHODS:
        method = METHODS[method]
    solver = method(fun, t0, y0, tf, vectorized=vectorized, **options)
    if t_eval is None:
        ts = [t0]
        ys = [y0]
    elif t_eval is not None and dense_output:
        ts = []
        ti = [t0]
        ys = []
    else:
        ts = []
        ys = []
    interpolants = []
    if events is not None:
        events, max_events, event_dir = prepare_events(events)
        event_count = np.zeros(len(events))
        if args is not None:
            events = [lambda t, x, event=event: event(t, x, *args) for event in events]
        g = [event(t0, y0) for event in events]
        t_events = [[] for _ in range(len(events))]
        y_events = [[] for _ in range(len(events))]
    else:
        t_events = None
        y_events = None
    status = None
    while status is None:
        message = solver.step()
        if solver.status == 'finished':
            status = 0
        elif solver.status == 'failed':
            status = -1
            break
        t_old = solver.t_old
        t = solver.t
        y = solver.y
        if dense_output:
            sol = solver.dense_output()
            interpolants.append(sol)
        else:
            sol = None
        if events is not None:
            g_new = [event(t, y) for event in events]
            active_events = find_active_events(g, g_new, event_dir)
            if active_events.size > 0:
                if sol is None:
                    sol = solver.dense_output()
                event_count[active_events] += 1
                root_indices, roots, terminate = handle_events(sol, events, active_events, event_count, max_events, t_old, t)
                for e, te in zip(root_indices, roots):
                    t_events[e].append(te)
                    y_events[e].append(sol(te))
                if terminate:
                    status = 1
                    t = roots[-1]
                    y = sol(t)
            g = g_new
        if t_eval is None:
            donot_append = len(ts) > 1 and ts[-1] == t and dense_output
            if not donot_append:
                ts.append(t)
                ys.append(y)
            elif len(interpolants) > 0:
                interpolants.pop()
        else:
            if solver.direction > 0:
                t_eval_i_new = np.searchsorted(t_eval, t, side='right')
                t_eval_step = t_eval[t_eval_i:t_eval_i_new]
            else:
                t_eval_i_new = np.searchsorted(t_eval, t, side='left')
                t_eval_step = t_eval[t_eval_i_new:t_eval_i][::-1]
            if t_eval_step.size > 0:
                if sol is None:
                    sol = solver.dense_output()
                ts.append(t_eval_step)
                ys.append(sol(t_eval_step))
                t_eval_i = t_eval_i_new
        if t_eval is not None and dense_output:
            ti.append(t)
    message = MESSAGES.get(status, message)
    if t_events is not None:
        t_events = [np.asarray(te) for te in t_events]
        y_events = [np.asarray(ye) for ye in y_events]
    if t_eval is None:
        ts = np.array(ts)
        ys = np.vstack(ys).T
    elif ts:
        ts = np.hstack(ts)
        ys = np.hstack(ys)
    if dense_output:
        if t_eval is None:
            sol = OdeSolution(ts, interpolants, alt_segment=True if method in [BDF, LSODA] else False)
        else:
            sol = OdeSolution(ti, interpolants, alt_segment=True if method in [BDF, LSODA] else False)
    else:
        sol = None
    return OdeResult(t=ts, y=ys, sol=sol, t_events=t_events, y_events=y_events, nfev=solver.nfev, njev=solver.njev, nlu=solver.nlu, status=status, message=message, success=status >= 0)
