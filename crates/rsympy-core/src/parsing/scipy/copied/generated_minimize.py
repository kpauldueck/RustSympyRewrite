# Copied from SciPy 1.18.1 by oracle/gen_tables_scipy_sources.py. Do not edit.
# Copyright (c) 2001-2002 Enthought, Inc. 2003, SciPy Developers; the licence
# is in crates/rsympy-scipy/LICENSE-SCIPY.
# From: optimize/_minimize
import numpy as np
from warnings import warn
from scipy._copied.shared import _minimize_cobyla, _minimize_cobyqa, _minimize_tnc, _minimize_trust_krylov, _minimize_trustregion_constr, _minimize_trustregion_exact, wrapped_inspect_signature
from scipy._copied.functions import FD_METHODS
from scipy._copied.result import Bounds, LinearConstraint, MemoizeJac, NonlinearConstraint, OptimizeResult, PreparedConstraint, _wrap_callback, new_bounds_to_old, new_constraint_to_old, old_bound_to_new, old_constraint_to_new
from scipy._copied.scalar import _minimize_scalar_bounded, _minimize_scalar_brent, _minimize_scalar_golden, _recover_from_bracket_error
from scipy._copied.smooth import _minimize_bfgs, _minimize_cg, _minimize_newtoncg
from scipy._copied.simplex import _minimize_neldermead, _minimize_powell
from scipy._copied.trust import _minimize_dogleg, _minimize_trust_ncg
from scipy._copied.lbfgsb import _minimize_lbfgsb
from scipy._copied.slsqp import _minimize_slsqp


MINIMIZE_METHODS = ['nelder-mead', 'powell', 'cg', 'bfgs', 'newton-cg', 'l-bfgs-b', 'tnc', 'cobyla', 'cobyqa', 'slsqp', 'trust-constr', 'dogleg', 'trust-ncg', 'trust-exact', 'trust-krylov']


MINIMIZE_METHODS_NEW_CB = ['nelder-mead', 'powell', 'cg', 'bfgs', 'newton-cg', 'l-bfgs-b', 'trust-constr', 'dogleg', 'trust-ncg', 'trust-exact', 'trust-krylov', 'cobyqa', 'cobyla', 'slsqp']


MINIMIZE_SCALAR_METHODS = ['brent', 'bounded', 'golden']


def minimize(fun, x0, args=(), method=None, jac=None, hess=None, hessp=None, bounds=None, constraints=(), tol=None, callback=None, options=None):
    x0 = np.atleast_1d(np.asarray(x0))
    if x0.ndim != 1:
        raise ValueError("'x0' must only have one dimension.")
    if x0.dtype.kind in np.typecodes['AllInteger']:
        x0 = np.asarray(x0, dtype=float)
    if not isinstance(args, tuple):
        args = (args,)
    if method is None:
        if constraints:
            method = 'SLSQP'
        elif bounds is not None:
            method = 'L-BFGS-B'
        else:
            method = 'BFGS'
    if callable(method):
        meth = '_custom'
    else:
        meth = method.lower()
    if options is None:
        options = {}
    if meth in ('nelder-mead', 'powell', 'cobyla', 'cobyqa') and bool(jac):
        warn(f'Method {method} does not use gradient information (jac).', RuntimeWarning, stacklevel=2)
    if meth not in ('newton-cg', 'dogleg', 'trust-ncg', 'trust-constr', 'trust-krylov', 'trust-exact', '_custom') and hess is not None:
        warn(f'Method {method} does not use Hessian information (hess).', RuntimeWarning, stacklevel=2)
    if meth not in ('newton-cg', 'trust-ncg', 'trust-constr', 'trust-krylov', '_custom') and hessp is not None:
        warn(f'Method {method} does not use Hessian-vector product information (hessp).', RuntimeWarning, stacklevel=2)
    if meth not in ('cobyla', 'cobyqa', 'slsqp', 'trust-constr', '_custom') and np.any(constraints):
        warn(f'Method {method} cannot handle constraints.', RuntimeWarning, stacklevel=2)
    if meth not in ('nelder-mead', 'powell', 'l-bfgs-b', 'cobyla', 'cobyqa', 'slsqp', 'tnc', 'trust-constr', '_custom') and bounds is not None:
        warn(f'Method {method} cannot handle bounds.', RuntimeWarning, stacklevel=2)
    if meth in ('l-bfgs-b', 'tnc', 'cobyla', 'cobyqa', 'slsqp') and options.get('return_all', False):
        warn(f'Method {method} does not support the return_all option.', RuntimeWarning, stacklevel=2)
    if callable(jac):
        pass
    elif jac is True:
        fun = MemoizeJac(fun)
        jac = fun.derivative
    elif jac in FD_METHODS and meth in ['trust-constr', 'bfgs', 'cg', 'l-bfgs-b', 'tnc', 'slsqp']:
        pass
    elif meth in ['trust-constr']:
        jac = '2-point'
    elif jac is None or bool(jac) is False:
        jac = None
    else:
        jac = None
    if tol is not None:
        options = dict(options)
        if meth == 'nelder-mead':
            options.setdefault('xatol', tol)
            options.setdefault('fatol', tol)
        if meth in ('newton-cg', 'powell', 'tnc'):
            options.setdefault('xtol', tol)
        if meth in ('powell', 'l-bfgs-b', 'tnc', 'slsqp'):
            options.setdefault('ftol', tol)
        if meth in ('bfgs', 'cg', 'l-bfgs-b', 'tnc', 'dogleg', 'trust-ncg', 'trust-exact', 'trust-krylov'):
            options.setdefault('gtol', tol)
        if meth in ('cobyla', '_custom'):
            options.setdefault('tol', tol)
        if meth == 'cobyqa':
            options.setdefault('final_tr_radius', tol)
        if meth == 'trust-constr':
            options.setdefault('xtol', tol)
            options.setdefault('gtol', tol)
            options.setdefault('barrier_tol', tol)
    if meth == '_custom':
        return method(fun, x0, args=args, jac=jac, hess=hess, hessp=hessp, bounds=bounds, constraints=constraints, callback=callback, **options)
    constraints = standardize_constraints(constraints, x0, meth)
    remove_vars = False
    if bounds is not None:
        bounds = standardize_bounds(bounds, x0, 'new')
        bounds = _validate_bounds(bounds, x0, meth)
        if meth in {'tnc', 'slsqp', 'l-bfgs-b'}:
            i_fixed = bounds.lb == bounds.ub
            if np.all(i_fixed):
                return _optimize_result_for_equal_bounds(fun, bounds, meth, args=args, constraints=constraints)
            fd_needed = not callable(jac)
            for con in constraints:
                if not callable(con.get('jac', None)):
                    fd_needed = True
            remove_vars = i_fixed.any() and (fd_needed or meth == 'tnc')
            if remove_vars:
                x_fixed = bounds.lb[i_fixed]
                x0 = x0[~i_fixed]
                bounds = _remove_from_bounds(bounds, i_fixed)
                fun = _Remove_From_Func(fun, i_fixed, x_fixed)
                if callable(callback):
                    sig = wrapped_inspect_signature(callback)
                    if set(sig.parameters) == {'intermediate_result'}:
                        print(callback)
                        callback = _Patch_Callback_Equal_Variables(callback, i_fixed, x_fixed)
                    else:
                        callback = _Remove_From_Func(callback, i_fixed, x_fixed)
                if callable(jac):
                    jac = _Remove_From_Func(jac, i_fixed, x_fixed, remove=1)
                constraints = [con.copy() for con in constraints]
                for con in constraints:
                    con['fun'] = _Remove_From_Func(con['fun'], i_fixed, x_fixed, min_dim=1, remove=0)
                    if callable(con.get('jac', None)):
                        con['jac'] = _Remove_From_Func(con['jac'], i_fixed, x_fixed, min_dim=2, remove=1)
        bounds = standardize_bounds(bounds, x0, meth)
    callback = _wrap_callback(callback, meth)
    if meth == 'nelder-mead':
        res = _minimize_neldermead(fun, x0, args, callback, bounds=bounds, **options)
    elif meth == 'powell':
        res = _minimize_powell(fun, x0, args, callback, bounds, **options)
    elif meth == 'cg':
        res = _minimize_cg(fun, x0, args, jac, callback, **options)
    elif meth == 'bfgs':
        res = _minimize_bfgs(fun, x0, args, jac, callback, **options)
    elif meth == 'newton-cg':
        res = _minimize_newtoncg(fun, x0, args, jac, hess, hessp, callback, **options)
    elif meth == 'l-bfgs-b':
        res = _minimize_lbfgsb(fun, x0, args, jac, bounds, callback=callback, **options)
    elif meth == 'tnc':
        res = _minimize_tnc(fun, x0, args, jac, bounds, callback=callback, **options)
    elif meth == 'cobyla':
        res = _minimize_cobyla(fun, x0, args, constraints, callback=callback, bounds=bounds, **options)
    elif meth == 'cobyqa':
        res = _minimize_cobyqa(fun, x0, args, bounds, constraints, callback, **options)
    elif meth == 'slsqp':
        res = _minimize_slsqp(fun, x0, args, jac, bounds, constraints, callback=callback, **options)
    elif meth == 'trust-constr':
        res = _minimize_trustregion_constr(fun, x0, args, jac, hess, hessp, bounds, constraints, callback=callback, **options)
    elif meth == 'dogleg':
        res = _minimize_dogleg(fun, x0, args, jac, hess, callback=callback, **options)
    elif meth == 'trust-ncg':
        res = _minimize_trust_ncg(fun, x0, args, jac, hess, hessp, callback=callback, **options)
    elif meth == 'trust-krylov':
        res = _minimize_trust_krylov(fun, x0, args, jac, hess, hessp, callback=callback, **options)
    elif meth == 'trust-exact':
        res = _minimize_trustregion_exact(fun, x0, args, jac, hess, callback=callback, **options)
    else:
        raise ValueError(f'Unknown solver {method}')
    if remove_vars:
        res.x = _add_to_array(res.x, i_fixed, x_fixed)
        res.jac = _add_to_array(res.jac, i_fixed, np.nan)
        if 'hess_inv' in res:
            res.hess_inv = None
    if getattr(callback, 'stop_iteration', False):
        res.success = False
        res.status = 99
        res.message = '`callback` raised `StopIteration`.'
    return res


def minimize_scalar(fun, bracket=None, bounds=None, args=(), method=None, tol=None, options=None):
    if not isinstance(args, tuple):
        args = (args,)
    if callable(method):
        meth = '_custom'
    elif method is None:
        meth = 'brent' if bounds is None else 'bounded'
    else:
        meth = method.lower()
    if options is None:
        options = {}
    if bounds is not None and meth in {'brent', 'golden'}:
        message = f"Use of `bounds` is incompatible with 'method={method}'."
        raise ValueError(message)
    if tol is not None:
        options = dict(options)
        if meth == 'bounded' and 'xatol' not in options:
            warn("Method 'bounded' does not support relative tolerance in x; defaulting to absolute tolerance.", RuntimeWarning, stacklevel=2)
            options['xatol'] = tol
        elif meth == '_custom':
            options.setdefault('tol', tol)
        else:
            options.setdefault('xtol', tol)
    disp = options.get('disp')
    if isinstance(disp, bool):
        options['disp'] = 2 * int(disp)
    if meth == '_custom':
        res = method(fun, args=args, bracket=bracket, bounds=bounds, **options)
    elif meth == 'brent':
        res = _recover_from_bracket_error(_minimize_scalar_brent, fun, bracket, args, **options)
    elif meth == 'bounded':
        if bounds is None:
            raise ValueError('The `bounds` parameter is mandatory for method `bounded`.')
        res = _minimize_scalar_bounded(fun, bounds, args, **options)
    elif meth == 'golden':
        res = _recover_from_bracket_error(_minimize_scalar_golden, fun, bracket, args, **options)
    else:
        raise ValueError(f'Unknown solver {method}')
    res.fun = np.asarray(res.fun)[()]
    res.x = np.reshape(res.x, res.fun.shape)[()]
    return res


def _remove_from_bounds(bounds, i_fixed):
    lb = bounds.lb[~i_fixed]
    ub = bounds.ub[~i_fixed]
    return Bounds(lb, ub)


class _Patch_Callback_Equal_Variables:

    def __init__(self, callback, i_fixed, x_fixed):
        self.callback = callback
        self.i_fixed = i_fixed
        self.x_fixed = x_fixed

    def __call__(self, intermediate_result):
        x_in = intermediate_result.x
        x_out = np.zeros_like(self.i_fixed, dtype=x_in.dtype)
        x_out[self.i_fixed] = self.x_fixed
        x_out[~self.i_fixed] = x_in
        intermediate_result.x = x_out
        return self.callback(intermediate_result)


class _Remove_From_Func:

    def __init__(self, fun_in, i_fixed, x_fixed, min_dim=None, remove=0):
        self.fun_in = fun_in
        self.i_fixed = i_fixed
        self.x_fixed = x_fixed
        self.min_dim = min_dim
        self.remove = remove

    def __call__(self, x_in, *args, **kwargs):
        x_out = np.zeros_like(self.i_fixed, dtype=x_in.dtype)
        x_out[self.i_fixed] = self.x_fixed
        x_out[~self.i_fixed] = x_in
        y_out = self.fun_in(x_out, *args, **kwargs)
        y_out = np.array(y_out)
        if self.min_dim == 1:
            y_out = np.atleast_1d(y_out)
        elif self.min_dim == 2:
            y_out = np.atleast_2d(y_out)
        if self.remove == 1:
            y_out = y_out[..., ~self.i_fixed]
        elif self.remove == 2:
            y_out = y_out[~self.i_fixed, ~self.i_fixed]
        return y_out


def _add_to_array(x_in, i_fixed, x_fixed):
    i_free = ~i_fixed
    if x_in.ndim == 2:
        i_free = i_free[:, None] @ i_free[None, :]
    x_out = np.zeros_like(i_free, dtype=x_in.dtype)
    x_out[~i_free] = x_fixed
    x_out[i_free] = x_in.ravel()
    return x_out


def _validate_bounds(bounds, x0, meth):
    msg = 'An upper bound is less than the corresponding lower bound.'
    if np.any(bounds.ub < bounds.lb):
        raise ValueError(msg)
    msg = 'The number of bounds is not compatible with the length of `x0`.'
    try:
        bounds.lb = np.broadcast_to(bounds.lb, x0.shape)
        bounds.ub = np.broadcast_to(bounds.ub, x0.shape)
    except Exception as e:
        raise ValueError(msg) from e
    return bounds


def standardize_bounds(bounds, x0, meth):
    if meth in {'trust-constr', 'powell', 'nelder-mead', 'cobyla', 'cobyqa', 'new'}:
        if not isinstance(bounds, Bounds):
            lb, ub = old_bound_to_new(bounds)
            bounds = Bounds(lb, ub)
    elif meth in ('l-bfgs-b', 'tnc', 'slsqp', 'old'):
        if isinstance(bounds, Bounds):
            bounds = new_bounds_to_old(bounds.lb, bounds.ub, x0.shape[0])
    return bounds


def standardize_constraints(constraints, x0, meth):
    all_constraint_types = (NonlinearConstraint, LinearConstraint, dict)
    new_constraint_types = all_constraint_types[:-1]
    if constraints is None:
        constraints = []
    elif isinstance(constraints, all_constraint_types):
        constraints = [constraints]
    else:
        constraints = list(constraints)
    if meth in ['trust-constr', 'cobyqa', 'new', 'cobyla']:
        for i, con in enumerate(constraints):
            if not isinstance(con, new_constraint_types):
                constraints[i] = old_constraint_to_new(i, con)
    else:
        for i, con in enumerate(list(constraints)):
            if isinstance(con, new_constraint_types):
                old_constraints = new_constraint_to_old(con, x0)
                constraints[i] = old_constraints[0]
                constraints.extend(old_constraints[1:])
    return constraints


def _optimize_result_for_equal_bounds(fun, bounds, method, args=(), constraints=()):
    success = True
    message = 'All independent variables were fixed by bounds.'
    x0 = bounds.lb
    if constraints:
        message = 'All independent variables were fixed by bounds at values that satisfy the constraints.'
        constraints = standardize_constraints(constraints, x0, 'new')
    maxcv = 0
    for c in constraints:
        pc = PreparedConstraint(c, x0)
        violation = pc.violation(x0)
        if np.sum(violation):
            maxcv = max(maxcv, np.max(violation))
            success = False
            message = f'All independent variables were fixed by bounds, but the independent variables do not satisfy the constraints exactly. (Maximum violation: {maxcv}).'
    return OptimizeResult(x=x0, fun=fun(x0, *args), success=success, message=message, nfev=1, njev=0, nhev=0)
