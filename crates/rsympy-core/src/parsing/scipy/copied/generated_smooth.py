# Copied from SciPy 1.18.1 by oracle/gen_tables_scipy_sources.py. Do not edit.
# Copyright (c) 2001-2002 Enthought, Inc. 2003, SciPy Developers; the licence
# is in crates/rsympy-scipy/LICENSE-SCIPY.
# From: optimize/_optimize
import numpy as np
from numpy import asarray
from numpy import zeros
import math
from scipy._copied.shared import LinearOperator
from scipy._copied.util import _call_callback_maybe_halt
from scipy._copied.functions import FD_METHODS
from scipy._copied.result import OptimizeResult, _LineSearchError, _check_positive_definite, _check_unknown_options, _epsilon, _line_search_wolfe12, _prepare_scalar_function, _print_success_message_or_warn, _status_message, _wrap_callback, approx_fhess_p, vecnorm


def fmin_bfgs(f, x0, fprime=None, args=(), gtol=1e-05, norm=np.inf, epsilon=_epsilon, maxiter=None, full_output=0, disp=1, retall=0, callback=None, xrtol=0, c1=0.0001, c2=0.9, hess_inv0=None):
    opts = {'gtol': gtol, 'norm': norm, 'eps': epsilon, 'disp': disp, 'maxiter': maxiter, 'return_all': retall, 'xrtol': xrtol, 'c1': c1, 'c2': c2, 'hess_inv0': hess_inv0}
    callback = _wrap_callback(callback)
    res = _minimize_bfgs(f, x0, args, fprime, callback=callback, **opts)
    if full_output:
        retlist = (res['x'], res['fun'], res['jac'], res['hess_inv'], res['nfev'], res['njev'], res['status'])
        if retall:
            retlist += (res['allvecs'],)
        return retlist
    elif retall:
        return (res['x'], res['allvecs'])
    else:
        return res['x']


def _minimize_bfgs(fun, x0, args=(), jac=None, callback=None, gtol=1e-05, norm=np.inf, eps=_epsilon, maxiter=None, disp=False, return_all=False, finite_diff_rel_step=None, xrtol=0, c1=0.0001, c2=0.9, hess_inv0=None, workers=None, **unknown_options):
    _check_unknown_options(unknown_options)
    _check_positive_definite(hess_inv0)
    retall = return_all
    x0 = asarray(x0).flatten()
    if x0.ndim == 0:
        x0 = x0.reshape((1,))
    if maxiter is None:
        maxiter = len(x0) * 200
    sf = _prepare_scalar_function(fun, x0, jac, args=args, epsilon=eps, finite_diff_rel_step=finite_diff_rel_step, workers=workers)
    f = sf.fun
    myfprime = sf.grad
    old_fval = f(x0)
    gfk = myfprime(x0)
    k = 0
    N = len(x0)
    I = np.eye(N, dtype=int)
    Hk = I if hess_inv0 is None else hess_inv0
    old_old_fval = old_fval + np.linalg.norm(gfk) / 2
    xk = x0
    if retall:
        allvecs = [x0]
    warnflag = 0
    gnorm = vecnorm(gfk, ord=norm)
    while gnorm > gtol and k < maxiter:
        pk = -np.dot(Hk, gfk)
        try:
            alpha_k, fc, gc, old_fval, old_old_fval, gfkp1 = _line_search_wolfe12(f, myfprime, xk, pk, gfk, old_fval, old_old_fval, amin=1e-100, amax=1e+100, c1=c1, c2=c2)
        except _LineSearchError:
            warnflag = 2
            break
        sk = alpha_k * pk
        xkp1 = xk + sk
        if retall:
            allvecs.append(xkp1)
        xk = xkp1
        if gfkp1 is None:
            gfkp1 = myfprime(xkp1)
        yk = gfkp1 - gfk
        gfk = gfkp1
        k += 1
        intermediate_result = OptimizeResult(x=xk, fun=old_fval)
        if _call_callback_maybe_halt(callback, intermediate_result):
            break
        gnorm = vecnorm(gfk, ord=norm)
        if gnorm <= gtol:
            break
        if alpha_k * vecnorm(pk) <= xrtol * (xrtol + vecnorm(xk)):
            break
        if not np.isfinite(old_fval):
            warnflag = 2
            break
        rhok_inv = np.dot(yk, sk)
        if rhok_inv == 0.0:
            rhok = 1000.0
            if disp:
                msg = 'Divide-by-zero encountered: rhok assumed large'
                _print_success_message_or_warn(True, msg)
        else:
            rhok = 1.0 / rhok_inv
        A1 = I - sk[:, np.newaxis] * yk[np.newaxis, :] * rhok
        A2 = I - yk[:, np.newaxis] * sk[np.newaxis, :] * rhok
        Hk = np.dot(A1, np.dot(Hk, A2)) + rhok * sk[:, np.newaxis] * sk[np.newaxis, :]
    fval = old_fval
    if warnflag == 2:
        msg = _status_message['pr_loss']
    elif k >= maxiter:
        warnflag = 1
        msg = _status_message['maxiter']
    elif np.isnan(gnorm) or np.isnan(fval) or np.isnan(xk).any():
        warnflag = 3
        msg = _status_message['nan']
    else:
        msg = _status_message['success']
    if disp:
        _print_success_message_or_warn(warnflag, msg)
        print(f'         Current function value: {fval:f}')
        print(f'         Iterations: {k:d}')
        print(f'         Function evaluations: {sf.nfev:d}')
        print(f'         Gradient evaluations: {sf.ngev:d}')
    result = OptimizeResult(fun=fval, jac=gfk, hess_inv=Hk, nfev=sf.nfev, njev=sf.ngev, status=warnflag, success=warnflag == 0, message=msg, x=xk, nit=k)
    if retall:
        result['allvecs'] = allvecs
    return result


def fmin_cg(f, x0, fprime=None, args=(), gtol=1e-05, norm=np.inf, epsilon=_epsilon, maxiter=None, full_output=0, disp=1, retall=0, callback=None, c1=0.0001, c2=0.4):
    opts = {'gtol': gtol, 'norm': norm, 'eps': epsilon, 'disp': disp, 'maxiter': maxiter, 'return_all': retall}
    callback = _wrap_callback(callback)
    res = _minimize_cg(f, x0, args, fprime, callback=callback, c1=c1, c2=c2, **opts)
    if full_output:
        retlist = (res['x'], res['fun'], res['nfev'], res['njev'], res['status'])
        if retall:
            retlist += (res['allvecs'],)
        return retlist
    elif retall:
        return (res['x'], res['allvecs'])
    else:
        return res['x']


def _minimize_cg(fun, x0, args=(), jac=None, callback=None, gtol=1e-05, norm=np.inf, eps=_epsilon, maxiter=None, disp=False, return_all=False, finite_diff_rel_step=None, c1=0.0001, c2=0.4, workers=None, **unknown_options):
    _check_unknown_options(unknown_options)
    retall = return_all
    x0 = asarray(x0).flatten()
    if maxiter is None:
        maxiter = len(x0) * 200
    sf = _prepare_scalar_function(fun, x0, jac=jac, args=args, epsilon=eps, finite_diff_rel_step=finite_diff_rel_step, workers=workers)
    f = sf.fun
    myfprime = sf.grad
    old_fval = f(x0)
    gfk = myfprime(x0)
    k = 0
    xk = x0
    old_old_fval = old_fval + np.linalg.norm(gfk) / 2
    if retall:
        allvecs = [xk]
    warnflag = 0
    pk = -gfk
    gnorm = vecnorm(gfk, ord=norm)
    sigma_3 = 0.01
    while gnorm > gtol and k < maxiter:
        deltak = np.dot(gfk, gfk)
        cached_step = [None]

        def polak_ribiere_powell_step(alpha, gfkp1=None):
            xkp1 = xk + alpha * pk
            if gfkp1 is None:
                gfkp1 = myfprime(xkp1)
            yk = gfkp1 - gfk
            beta_k = max(0, np.dot(yk, gfkp1) / deltak)
            pkp1 = -gfkp1 + beta_k * pk
            gnorm = vecnorm(gfkp1, ord=norm)
            return (alpha, xkp1, pkp1, gfkp1, gnorm)

        def descent_condition(alpha, xkp1, fp1, gfkp1):
            cached_step[:] = polak_ribiere_powell_step(alpha, gfkp1)
            alpha, xk, pk, gfk, gnorm = cached_step
            if gnorm <= gtol:
                return True
            return np.dot(pk, gfk) <= -sigma_3 * np.dot(gfk, gfk)
        try:
            alpha_k, fc, gc, old_fval, old_old_fval, gfkp1 = _line_search_wolfe12(f, myfprime, xk, pk, gfk, old_fval, old_old_fval, c1=c1, c2=c2, amin=1e-100, amax=1e+100, extra_condition=descent_condition)
        except _LineSearchError:
            warnflag = 2
            break
        if alpha_k == cached_step[0]:
            alpha_k, xk, pk, gfk, gnorm = cached_step
        else:
            alpha_k, xk, pk, gfk, gnorm = polak_ribiere_powell_step(alpha_k, gfkp1)
        if retall:
            allvecs.append(xk)
        k += 1
        intermediate_result = OptimizeResult(x=xk, fun=old_fval)
        if _call_callback_maybe_halt(callback, intermediate_result):
            break
    fval = old_fval
    if warnflag == 2:
        msg = _status_message['pr_loss']
    elif k >= maxiter:
        warnflag = 1
        msg = _status_message['maxiter']
    elif np.isnan(gnorm) or np.isnan(fval) or np.isnan(xk).any():
        warnflag = 3
        msg = _status_message['nan']
    else:
        msg = _status_message['success']
    if disp:
        _print_success_message_or_warn(warnflag, msg)
        print(f'         Current function value: {fval:f}')
        print(f'         Iterations: {k:d}')
        print(f'         Function evaluations: {sf.nfev:d}')
        print(f'         Gradient evaluations: {sf.ngev:d}')
    result = OptimizeResult(fun=fval, jac=gfk, nfev=sf.nfev, njev=sf.ngev, status=warnflag, success=warnflag == 0, message=msg, x=xk, nit=k)
    if retall:
        result['allvecs'] = allvecs
    return result


def fmin_ncg(f, x0, fprime, fhess_p=None, fhess=None, args=(), avextol=1e-05, epsilon=_epsilon, maxiter=None, full_output=0, disp=1, retall=0, callback=None, c1=0.0001, c2=0.9):
    opts = {'xtol': avextol, 'eps': epsilon, 'maxiter': maxiter, 'disp': disp, 'return_all': retall}
    callback = _wrap_callback(callback)
    res = _minimize_newtoncg(f, x0, args, fprime, fhess, fhess_p, callback=callback, c1=c1, c2=c2, **opts)
    if full_output:
        retlist = (res['x'], res['fun'], res['nfev'], res['njev'], res['nhev'], res['status'])
        if retall:
            retlist += (res['allvecs'],)
        return retlist
    elif retall:
        return (res['x'], res['allvecs'])
    else:
        return res['x']


def _minimize_newtoncg(fun, x0, args=(), jac=None, hess=None, hessp=None, callback=None, xtol=1e-05, eps=_epsilon, maxiter=None, disp=False, return_all=False, c1=0.0001, c2=0.9, workers=None, **unknown_options):
    _check_unknown_options(unknown_options)
    if jac is None:
        raise ValueError('Jacobian is required for Newton-CG method')
    fhess_p = hessp
    fhess = hess
    avextol = xtol
    epsilon = eps
    retall = return_all
    x0 = asarray(x0).flatten()
    sf = _prepare_scalar_function(fun, x0, jac, args=args, epsilon=eps, hess=hess, workers=workers)
    f = sf.fun
    fprime = sf.grad
    _h = sf.hess(x0)
    if hess in FD_METHODS or isinstance(_h, LinearOperator):
        fhess = None

        def _hessp(x, p, *args):
            return sf.hess(x).dot(p)
        fhess_p = _hessp

    def terminate(warnflag, msg):
        if disp:
            _print_success_message_or_warn(warnflag, msg)
            print(f'         Current function value: {old_fval:f}')
            print(f'         Iterations: {k:d}')
            print(f'         Function evaluations: {sf.nfev:d}')
            print(f'         Gradient evaluations: {sf.ngev:d}')
            print(f'         Hessian evaluations: {hcalls:d}')
        fval = old_fval
        result = OptimizeResult(fun=fval, jac=gfk, nfev=sf.nfev, njev=sf.ngev, nhev=hcalls, status=warnflag, success=warnflag == 0, message=msg, x=xk, nit=k)
        if retall:
            result['allvecs'] = allvecs
        return result
    hcalls = 0
    if maxiter is None:
        maxiter = len(x0) * 200
    cg_maxiter = 20 * len(x0)
    xtol = len(x0) * avextol
    update_l1norm = np.finfo(float).max
    xk = np.copy(x0)
    if retall:
        allvecs = [xk]
    k = 0
    gfk = None
    old_fval = f(x0)
    old_old_fval = None
    float64eps = np.finfo(np.float64).eps
    while update_l1norm > xtol:
        if k >= maxiter:
            msg = 'Warning: ' + _status_message['maxiter']
            return terminate(1, msg)
        b = -fprime(xk)
        maggrad = np.linalg.norm(b, ord=1)
        eta = min(0.5, math.sqrt(maggrad))
        termcond = eta * maggrad
        xsupi = zeros(len(x0), dtype=x0.dtype)
        ri = -b
        psupi = -ri
        i = 0
        dri0 = np.dot(ri, ri)
        if fhess is not None:
            A = sf.hess(xk)
            hcalls += 1
        for k2 in range(cg_maxiter):
            if np.add.reduce(np.abs(ri)) <= termcond:
                break
            if fhess is None:
                if fhess_p is None:
                    Ap = approx_fhess_p(xk, psupi, fprime, epsilon)
                else:
                    Ap = fhess_p(xk, psupi, *args)
                    hcalls += 1
            else:
                Ap = A.dot(psupi)
            Ap = asarray(Ap).squeeze()
            curv = np.dot(psupi, Ap)
            if 0 <= curv <= 3 * float64eps:
                break
            elif curv < 0:
                if i > 0:
                    break
                else:
                    xsupi = dri0 / -curv * b
                    break
            alphai = dri0 / curv
            xsupi += alphai * psupi
            ri += alphai * Ap
            dri1 = np.dot(ri, ri)
            betai = dri1 / dri0
            psupi = -ri + betai * psupi
            i += 1
            dri0 = dri1
        else:
            msg = "Warning: CG iterations didn't converge. The Hessian is not positive definite."
            return terminate(3, msg)
        pk = xsupi
        gfk = -b
        try:
            alphak, fc, gc, old_fval, old_old_fval, gfkp1 = _line_search_wolfe12(f, fprime, xk, pk, gfk, old_fval, old_old_fval, c1=c1, c2=c2)
        except _LineSearchError:
            msg = 'Warning: ' + _status_message['pr_loss']
            return terminate(2, msg)
        update = alphak * pk
        xk += update
        if retall:
            allvecs.append(xk)
        k += 1
        intermediate_result = OptimizeResult(x=xk, fun=old_fval)
        if _call_callback_maybe_halt(callback, intermediate_result):
            return terminate(5, '')
        update_l1norm = np.linalg.norm(update, ord=1)
    else:
        if np.isnan(old_fval) or np.isnan(update_l1norm):
            return terminate(3, _status_message['nan'])
        msg = _status_message['success']
        return terminate(0, msg)
