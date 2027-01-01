# Copied from SciPy 1.18.1 by oracle/gen_tables_scipy_sources.py. Do not edit.
# Copyright (c) 2001-2002 Enthought, Inc. 2003, SciPy Developers; the licence
# is in crates/rsympy-scipy/LICENSE-SCIPY.
# From: optimize/_slsqp_py
import numpy as np

from scipy._copied.shared import HAS_ILP64, array_namespace, lanorm, slsqp, xpx
from scipy._copied.util import _call_callback_maybe_halt
from scipy._copied.numdiff import approx_derivative
from scipy._copied.result import OptimizeResult, _arr_to_scalar, _check_clip_x, _check_unknown_options, _clip_x_for_func, _prepare_scalar_function, _wrap_callback, old_bound_to_new


_epsilon = np.sqrt(np.finfo(np.float64).eps)


def approx_jacobian(x, func, epsilon, *args):
    jac = approx_derivative(func, x, method='2-point', abs_step=epsilon, args=args)
    return np.atleast_2d(jac)


def fmin_slsqp(func, x0, eqcons=(), f_eqcons=None, ieqcons=(), f_ieqcons=None, bounds=(), fprime=None, fprime_eqcons=None, fprime_ieqcons=None, args=(), iter=100, acc=1e-06, iprint=1, disp=None, full_output=0, epsilon=_epsilon, callback=None):
    if disp is not None:
        iprint = disp
    callback = _wrap_callback(callback, 'slsqp')
    opts = {'maxiter': iter, 'ftol': acc, 'iprint': iprint, 'disp': iprint != 0, 'eps': epsilon, 'callback': callback}
    cons = ()
    cons += tuple(({'type': 'eq', 'fun': c, 'args': args} for c in eqcons))
    cons += tuple(({'type': 'ineq', 'fun': c, 'args': args} for c in ieqcons))
    if f_eqcons:
        cons += ({'type': 'eq', 'fun': f_eqcons, 'jac': fprime_eqcons, 'args': args},)
    if f_ieqcons:
        cons += ({'type': 'ineq', 'fun': f_ieqcons, 'jac': fprime_ieqcons, 'args': args},)
    res = _minimize_slsqp(func, x0, args, jac=fprime, bounds=bounds, constraints=cons, **opts)
    if full_output:
        return (res['x'], res['fun'], res['nit'], res['status'], res['message'])
    else:
        return res['x']


def _minimize_slsqp(func, x0, args=(), jac=None, bounds=None, constraints=(), maxiter=100, ftol=1e-06, iprint=1, disp=False, eps=_epsilon, callback=None, finite_diff_rel_step=None, workers=None, **unknown_options):
    _check_unknown_options(unknown_options)
    acc = ftol
    epsilon = eps
    if not disp:
        iprint = 0
    xp = array_namespace(x0)
    x0 = xpx.atleast_nd(xp.asarray(x0), ndim=1, xp=xp)
    dtype = xp.float64
    if xp.isdtype(x0.dtype, 'real floating'):
        dtype = x0.dtype
    x = xp.reshape(xp.astype(x0, dtype), -1)
    if bounds is None or len(bounds) == 0:
        new_bounds = (-np.inf, np.inf)
    else:
        new_bounds = old_bound_to_new(bounds)
    x = np.clip(x, new_bounds[0], new_bounds[1])
    if isinstance(constraints, dict):
        constraints = (constraints,)
    cons = {'eq': (), 'ineq': ()}
    for ic, con in enumerate(constraints):
        try:
            ctype = con['type'].lower()
        except KeyError as e:
            raise KeyError(f'Constraint {ic} has no type defined.') from e
        except TypeError as e:
            raise TypeError('Constraints must be defined using a dictionary.') from e
        except AttributeError as e:
            raise TypeError("Constraint's type must be a string.") from e
        else:
            if ctype not in ['eq', 'ineq']:
                raise ValueError(f"Unknown constraint type '{con['type']}'.")
        if 'fun' not in con:
            raise ValueError(f'Constraint {ic} has no function defined.')
        cjac = con.get('jac')
        if cjac is None:

            def cjac_factory(fun):

                def cjac(x, *args):
                    x = _check_clip_x(x, new_bounds)
                    if jac in ['2-point', '3-point', 'cs']:
                        return approx_derivative(fun, x, method=jac, args=args, rel_step=finite_diff_rel_step, bounds=new_bounds)
                    else:
                        return approx_derivative(fun, x, method='2-point', abs_step=epsilon, args=args, bounds=new_bounds)
                return cjac
            cjac = cjac_factory(con['fun'])
        cons[ctype] += ({'fun': con['fun'], 'jac': cjac, 'args': con.get('args', ())},)
    exit_modes = {-1: 'Gradient evaluation required (g & a)', 0: 'Optimization terminated successfully', 1: 'Function evaluation required (f & c)', 2: 'More equality constraints than independent variables', 3: 'More than 3*n iterations in LSQ subproblem', 4: 'Inequality constraints incompatible', 5: 'Singular matrix E in LSQ subproblem', 6: 'Singular matrix C in LSQ subproblem', 7: 'Rank-deficient equality constraint subproblem HFTI', 8: 'Positive directional derivative for linesearch', 9: 'Iteration limit reached'}
    meq = sum(map(len, [np.atleast_1d(c['fun'](x, *c['args'])) for c in cons['eq']]))
    mieq = sum(map(len, [np.atleast_1d(c['fun'](x, *c['args'])) for c in cons['ineq']]))
    m = meq + mieq
    n = len(x)
    if bounds is None or len(bounds) == 0:
        xl = np.empty(n, dtype=float)
        xu = np.empty(n, dtype=float)
        xl.fill(np.nan)
        xu.fill(np.nan)
    else:
        bnds = np.array([(_arr_to_scalar(lo), _arr_to_scalar(up)) for lo, up in bounds], float)
        if bnds.shape[0] != n:
            raise IndexError('SLSQP Error: the length of bounds is not compatible with that of x0.')
        with np.errstate(invalid='ignore'):
            bnderr = bnds[:, 0] > bnds[:, 1]
        if bnderr.any():
            raise ValueError(f"SLSQP Error: lb > ub in bounds {', '.join((str(b) for b in bnderr))}.")
        xl, xu = (bnds[:, 0].copy(), bnds[:, 1].copy())
        infbnd = ~np.isfinite(bnds)
        xl[infbnd[:, 0]] = np.nan
        xu[infbnd[:, 1]] = np.nan
    sf = _prepare_scalar_function(func, x, jac=jac, args=args, epsilon=eps, finite_diff_rel_step=finite_diff_rel_step, bounds=new_bounds, workers=workers)
    wrapped_fun = _clip_x_for_func(sf.fun, new_bounds)
    wrapped_grad = _clip_x_for_func(sf.grad, new_bounds)
    state_dict = {'acc': acc, 'alpha': 0.0, 'f0': 0.0, 'gs': 0.0, 'h1': 0.0, 'h2': 0.0, 'h3': 0.0, 'h4': 0.0, 't': 0.0, 't0': 0.0, 'tol': 10.0 * acc, 'exact': 0, 'inconsistent': 0, 'reset': 0, 'iter': 0, 'itermax': int(maxiter), 'line': 0, 'm': m, 'meq': meq, 'mode': 0, 'n': n}
    if iprint >= 2:
        print(f"{'NIT':>5} {'FC':>5} {'OBJFUN':>16} {'GNORM':>16}")
    indices = np.zeros([max(m + 2 * n + 2, 1)], dtype=np.int64 if HAS_ILP64 else np.int32)
    buffer_size = n * (n + 1) // 2 + 3 * m * n - (m + 5 * n + 7) * meq + 9 * m + 8 * n * n + 35 * n + meq * meq + 28
    if mieq == 0:
        buffer_size += 2 * n * (n + 1)
    buffer = np.zeros(max(buffer_size, 1), dtype=np.float64)
    fx = wrapped_fun(x)
    g = wrapped_grad(x)
    mult = np.zeros([max(1, m + 2 * n + 2)], dtype=np.float64)
    C = np.zeros([max(1, m), n], dtype=np.float64, order='F')
    d = np.zeros([max(1, m)], dtype=np.float64)
    _eval_con_normals(C, x, cons, m, meq)
    _eval_constraint(d, x, cons, m, meq)
    iter_prev = 0
    while True:
        slsqp(state_dict, fx, g, C, d, x, mult, xl, xu, buffer, indices)
        if state_dict['mode'] == 1:
            fx = sf.fun(x)
            _eval_constraint(d, x, cons, m, meq)
        if state_dict['mode'] == -1:
            g = sf.grad(x)
            _eval_con_normals(C, x, cons, m, meq)
        if state_dict['iter'] > iter_prev:
            if callback is not None:
                intermediate_result = OptimizeResult(x=np.copy(x), fun=fx)
                if _call_callback_maybe_halt(callback, intermediate_result):
                    break
            if iprint >= 2:
                print(f"{state_dict['iter']:5d} {sf.nfev:5d} {fx:16.6E} {lanorm(g):16.6E}")
        if abs(state_dict['mode']) != 1:
            break
        iter_prev = state_dict['iter']
    if iprint >= 1:
        print(exit_modes[state_dict['mode']] + f"    (Exit mode {state_dict['mode']})")
        print('            Current function value:', fx)
        print('            Iterations:', state_dict['iter'])
        print('            Function evaluations:', sf.nfev)
        print('            Gradient evaluations:', sf.ngev)
    return OptimizeResult(x=x, fun=fx, jac=g, nit=state_dict['iter'], nfev=sf.nfev, njev=sf.ngev, status=state_dict['mode'], message=exit_modes[state_dict['mode']], success=state_dict['mode'] == 0, multipliers=mult[:m])


def _eval_constraint(d, x, cons, m, meq):
    if m == 0:
        return
    if meq > 0:
        row = 0
        for con in cons['eq']:
            temp = np.atleast_1d(con['fun'](x, *con['args'])).ravel()
            d[row:row + len(temp)] = temp
            row += len(temp)
    if m > meq:
        row = meq
        for con in cons['ineq']:
            temp = np.atleast_1d(con['fun'](x, *con['args'])).ravel()
            d[row:row + len(temp)] = temp
            row += len(temp)
    return


def _eval_con_normals(C, x, cons, m, meq):
    if m == 0:
        return
    if meq > 0:
        row = 0
        for con in cons['eq']:
            temp = np.atleast_2d(con['jac'](x, *con['args']))
            C[row:row + temp.shape[0], :] = temp
            row += temp.shape[0]
    if m > meq:
        row = meq
        for con in cons['ineq']:
            temp = np.atleast_2d(con['jac'](x, *con['args']))
            C[row:row + temp.shape[0], :] = temp
            row += temp.shape[0]
    return
