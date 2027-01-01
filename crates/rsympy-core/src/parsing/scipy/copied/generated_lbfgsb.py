# Copied from SciPy 1.18.1 by oracle/gen_tables_scipy_sources.py. Do not edit.
# Copyright (c) 2001-2002 Enthought, Inc. 2003, SciPy Developers; the licence
# is in crates/rsympy-scipy/LICENSE-SCIPY.
# From: optimize/_lbfgsb_py
import numpy as np

from scipy._copied.shared import HAS_ILP64, LinearOperator, _lbfgsb
from scipy._copied.util import _call_callback_maybe_halt
from scipy._copied.result import MemoizeJac, OptimizeResult, _check_unknown_options, _prepare_scalar_function, _wrap_callback, old_bound_to_new


status_messages = {0: 'START', 1: 'NEW_X', 2: 'RESTART', 3: 'FG', 4: 'CONVERGENCE', 5: 'STOP', 6: 'WARNING', 7: 'ERROR', 8: 'ABNORMAL'}


task_messages = {0: '', 301: '', 302: '', 401: 'NORM OF PROJECTED GRADIENT <= PGTOL', 402: 'RELATIVE REDUCTION OF F <= FACTR*EPSMCH', 501: 'CPU EXCEEDING THE TIME LIMIT', 502: 'TOTAL NO. OF F,G EVALUATIONS EXCEEDS LIMIT', 503: 'PROJECTED GRADIENT IS SUFFICIENTLY SMALL', 504: 'TOTAL NO. OF ITERATIONS REACHED LIMIT', 505: 'CALLBACK REQUESTED HALT', 601: 'ROUNDING ERRORS PREVENT PROGRESS', 602: 'STP = STPMAX', 603: 'STP = STPMIN', 604: 'XTOL TEST SATISFIED', 701: 'NO FEASIBLE SOLUTION', 702: 'FACTR < 0', 703: 'FTOL < 0', 704: 'GTOL < 0', 705: 'XTOL < 0', 706: 'STP < STPMIN', 707: 'STP > STPMAX', 708: 'STPMIN < 0', 709: 'STPMAX < STPMIN', 710: 'INITIAL G >= 0', 711: 'M <= 0', 712: 'N <= 0', 713: 'INVALID NBD'}


def fmin_l_bfgs_b(func, x0, fprime=None, args=(), approx_grad=0, bounds=None, m=10, factr=10000000.0, pgtol=1e-05, epsilon=1e-08, maxfun=15000, maxiter=15000, callback=None, maxls=20):
    if approx_grad:
        fun = func
        jac = None
    elif fprime is None:
        fun = MemoizeJac(func)
        jac = fun.derivative
    else:
        fun = func
        jac = fprime
    callback = _wrap_callback(callback)
    opts = {'maxcor': m, 'ftol': factr * np.finfo(float).eps, 'gtol': pgtol, 'eps': epsilon, 'maxfun': maxfun, 'maxiter': maxiter, 'callback': callback, 'maxls': maxls}
    res = _minimize_lbfgsb(fun, x0, args=args, jac=jac, bounds=bounds, **opts)
    d = {'grad': res['jac'], 'task': res['message'], 'funcalls': res['nfev'], 'nit': res['nit'], 'warnflag': res['status']}
    f = res['fun']
    x = res['x']
    return (x, f, d)


def _minimize_lbfgsb(fun, x0, args=(), jac=None, bounds=None, maxcor=10, ftol=2.220446049250313e-09, gtol=1e-05, eps=1e-08, maxfun=15000, maxiter=15000, callback=None, maxls=20, finite_diff_rel_step=None, workers=None, **unknown_options):
    _check_unknown_options(unknown_options)
    m = maxcor
    pgtol = gtol
    factr = ftol / np.finfo(float).eps
    x0 = np.asarray(x0).ravel()
    n, = x0.shape
    if bounds is None:
        pass
    elif len(bounds) != n:
        raise ValueError('length of x0 != length of bounds')
    else:
        bounds = np.array(old_bound_to_new(bounds))
        if (bounds[0] > bounds[1]).any():
            raise ValueError('LBFGSB - one of the lower bounds is greater than an upper bound.')
        x0 = np.clip(x0, bounds[0], bounds[1])
    sf = _prepare_scalar_function(fun, x0, jac=jac, args=args, epsilon=eps, bounds=bounds, finite_diff_rel_step=finite_diff_rel_step, workers=workers)
    func_and_grad = sf.fun_and_grad
    int_dtype = np.int64 if HAS_ILP64 else np.int32
    nbd = np.zeros(n, dtype=int_dtype)
    low_bnd = np.zeros(n, dtype=np.float64)
    upper_bnd = np.zeros(n, dtype=np.float64)
    bounds_map = {(-np.inf, np.inf): 0, (1, np.inf): 1, (1, 1): 2, (-np.inf, 1): 3}
    if bounds is not None:
        for i in range(0, n):
            L, U = (bounds[0, i], bounds[1, i])
            if not np.isinf(L):
                low_bnd[i] = L
                L = 1
            if not np.isinf(U):
                upper_bnd[i] = U
                U = 1
            nbd[i] = bounds_map[L, U]
    if not maxls > 0:
        raise ValueError('maxls must be positive.')
    x = np.array(x0, dtype=np.float64)
    f = np.array(0.0, dtype=np.float64)
    g = np.zeros((n,), dtype=np.float64)
    wa = np.zeros(2 * m * n + 5 * n + 11 * m * m + 8 * m, np.float64)
    iwa = np.zeros(3 * n, dtype=int_dtype)
    task = np.zeros(2, dtype=int_dtype)
    ln_task = np.zeros(2, dtype=int_dtype)
    lsave = np.zeros(4, dtype=int_dtype)
    isave = np.zeros(44, dtype=int_dtype)
    dsave = np.zeros(29, dtype=np.float64)
    n_iterations = 0
    solver = _lbfgsb()
    while True:
        g = g.astype(np.float64)
        solver.setulb(m, x, low_bnd, upper_bnd, nbd, f, g, factr, pgtol, wa, iwa, task, lsave, isave, dsave, maxls, ln_task)
        if task[0] == 3:
            f, g = func_and_grad(x)
        elif task[0] == 1:
            n_iterations += 1
            intermediate_result = OptimizeResult(x=x, fun=f)
            if _call_callback_maybe_halt(callback, intermediate_result):
                task[0] = 5
                task[1] = 505
            if n_iterations >= maxiter:
                task[0] = 5
                task[1] = 504
            elif sf.nfev > maxfun:
                task[0] = 5
                task[1] = 502
        else:
            break
    if task[0] == 4:
        warnflag = 0
    elif sf.nfev > maxfun or n_iterations >= maxiter:
        warnflag = 1
    else:
        warnflag = 2
    s = wa[0:m * n].reshape(m, n)
    y = wa[m * n:2 * m * n].reshape(m, n)
    n_bfgs_updates = isave[30]
    n_corrs = min(n_bfgs_updates, maxcor)
    hess_inv = LbfgsInvHessProduct(s[:n_corrs], y[:n_corrs])
    msg = status_messages[task[0]] + ': ' + task_messages[task[1]]
    return OptimizeResult(fun=f, jac=g, nfev=sf.nfev, njev=sf.ngev, nit=n_iterations, status=warnflag, message=msg, x=x, success=warnflag == 0, hess_inv=hess_inv)


class LbfgsInvHessProduct(LinearOperator):

    def __init__(self, sk, yk):
        if sk.shape != yk.shape or sk.ndim != 2:
            raise ValueError('sk and yk must have matching shape, (n_corrs, n)')
        n_corrs, n = sk.shape
        super().__init__(dtype=np.float64, shape=(n, n))
        self.sk = sk
        self.yk = yk
        self.n_corrs = n_corrs
        self.rho = 1 / np.einsum('ij,ij->i', sk, yk)

    def _matvec(self, x):
        s, y, n_corrs, rho = (self.sk, self.yk, self.n_corrs, self.rho)
        q = np.array(x, dtype=self.dtype, copy=True)
        if q.ndim == 2 and q.shape[1] == 1:
            q = q.reshape(-1)
        alpha = np.empty(n_corrs)
        for i in range(n_corrs - 1, -1, -1):
            alpha[i] = rho[i] * np.dot(s[i], q)
            q = q - alpha[i] * y[i]
        r = q
        for i in range(n_corrs):
            beta = rho[i] * np.dot(y[i], r)
            r = r + s[i] * (alpha[i] - beta)
        return r

    def _matmat(self, X):
        s, y, n_corrs, rho = (self.sk, self.yk, self.n_corrs, self.rho)
        Q = np.array(X, dtype=self.dtype, copy=True)
        alpha = np.empty((n_corrs, Q.shape[1]))
        for i in range(n_corrs - 1, -1, -1):
            alpha[i] = rho[i] * np.dot(s[i], Q)
            Q -= alpha[i] * y[i][:, np.newaxis]
        R = Q
        for i in range(n_corrs):
            beta = rho[i] * np.dot(y[i], R)
            R += s[i][:, np.newaxis] * (alpha[i] - beta)
        return R

    def todense(self):
        I_arr = np.eye(*self.shape, dtype=self.dtype)
        return self._matmat(I_arr)
