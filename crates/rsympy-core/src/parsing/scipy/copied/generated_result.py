# Copied from SciPy 1.18.1 by oracle/gen_tables_scipy_sources.py. Do not edit.
# Copyright (c) 2001-2002 Enthought, Inc. 2003, SciPy Developers; the licence
# is in crates/rsympy-scipy/LICENSE-SCIPY.
# From: optimize/_optimize, optimize/_constraints
import numpy as np
from numpy import sqrt
from warnings import catch_warnings
from warnings import filterwarnings
from warnings import simplefilter
from warnings import warn
import warnings
from scipy._copied.shared import LinAlgError, array_namespace, check_random_state, cholesky, issparse, issymmetric, wrapped_inspect_signature, xp_promote, xpx
from scipy._copied.util import _RichResult
from scipy._copied.hessians import BFGS
from scipy._copied.linesearch import LineSearchWarning, line_search_wolfe1, line_search_wolfe2
from scipy._copied.numdiff import approx_derivative
from scipy._copied.functions import FD_METHODS, IdentityVectorFunction, LinearVectorFunction, ScalarFunction, VectorFunction


_status_message = {'success': 'Optimization terminated successfully.', 'maxfev': 'Maximum number of function evaluations has been exceeded.', 'maxiter': 'Maximum number of iterations has been exceeded.', 'pr_loss': 'Desired error not necessarily achieved due to precision loss.', 'nan': 'NaN result encountered.', 'out_of_bounds': 'The result is outside of the provided bounds.'}


class MemoizeJac:

    def __init__(self, fun):
        self.fun = fun
        self.jac = None
        self._value = None
        self.x = None

    def _compute_if_needed(self, x, *args):
        if not np.all(x == self.x) or self._value is None or self.jac is None:
            self.x = np.asarray(x).copy()
            fg = self.fun(x, *args)
            self.jac = fg[1]
            self._value = fg[0]

    def __call__(self, x, *args):
        self._compute_if_needed(x, *args)
        return self._value

    def derivative(self, x, *args):
        self._compute_if_needed(x, *args)
        return self.jac


def _wrap_callback(callback, method=None):
    if callback is None or method in {'tnc', 'cobyla', 'cobyqa'}:
        return callback
    sig = wrapped_inspect_signature(callback)
    if set(sig.parameters) == {'intermediate_result'}:

        def wrapped_callback(res):
            return callback(intermediate_result=res)
    elif method == 'trust-constr':

        def wrapped_callback(res):
            return callback(np.copy(res.x), res)
    elif method == 'differential_evolution':

        def wrapped_callback(res):
            return callback(np.copy(res.x), res.convergence)
    else:

        def wrapped_callback(res):
            return callback(np.copy(res.x))
    wrapped_callback.stop_iteration = False
    return wrapped_callback


class OptimizeResult(_RichResult):
    pass


class OptimizeWarning(UserWarning):
    pass


def _check_positive_definite(Hk):

    def is_pos_def(A):
        if issymmetric(A):
            try:
                cholesky(A)
                return True
            except LinAlgError:
                return False
        else:
            return False
    if Hk is not None:
        if not is_pos_def(Hk):
            raise ValueError("'hess_inv0' matrix isn't positive definite.")


def _check_unknown_options(unknown_options):
    if unknown_options:
        msg = ', '.join(map(str, unknown_options.keys()))
        warnings.warn(f'Unknown solver options: {msg}', OptimizeWarning, stacklevel=4)


def is_finite_scalar(x):
    return np.size(x) == 1 and np.isfinite(x)


_epsilon = sqrt(np.finfo(float).eps)


def vecnorm(x, ord=2):
    if ord == np.inf:
        return np.amax(np.abs(x))
    elif ord == -np.inf:
        return np.amin(np.abs(x))
    else:
        return np.sum(np.abs(x) ** ord, axis=0) ** (1.0 / ord)


def _prepare_scalar_function(fun, x0, jac=None, args=(), bounds=None, epsilon=None, finite_diff_rel_step=None, hess=None, workers=None):
    if callable(jac):
        grad = jac
    elif jac in FD_METHODS:
        epsilon = None
        grad = jac
    else:
        grad = '2-point'
        epsilon = epsilon
    if hess is None:

        def hess(x, *args):
            return None
    if bounds is None:
        bounds = (-np.inf, np.inf)
    workers = workers or map
    sf = ScalarFunction(fun, x0, args, grad, hess, finite_diff_rel_step, bounds, epsilon=epsilon, workers=workers)
    return sf


def _clip_x_for_func(func, bounds):

    def eval(x):
        x = _check_clip_x(x, bounds)
        return func(x)
    return eval


def _check_clip_x(x, bounds):
    if (x < bounds[0]).any() or (x > bounds[1]).any():
        warnings.warn('Values in x were outside bounds during a minimize step, clipping to bounds', RuntimeWarning, stacklevel=3)
        x = np.clip(x, bounds[0], bounds[1])
        return x
    return x


def rosen(x):
    xp = array_namespace(x)
    x = xp_promote(x, force_floating=True, xp=xp)
    r = xp.sum(100.0 * (x[1:] - x[:-1] ** 2.0) ** 2.0 + (1 - x[:-1]) ** 2.0, axis=0, dtype=x.dtype)
    return r


def rosen_der(x):
    xp = array_namespace(x)
    x = xp_promote(x, force_floating=True, xp=xp)
    xm = x[1:-1]
    xm_m1 = x[:-2]
    xm_p1 = x[2:]
    der = xp.zeros_like(x)
    der[1:-1] = 200 * (xm - xm_m1 ** 2) - 400 * (xm_p1 - xm ** 2) * xm - 2 * (1 - xm)
    der[0] = -400 * x[0] * (x[1] - x[0] ** 2) - 2 * (1 - x[0])
    der[-1] = 200 * (x[-1] - x[-2] ** 2)
    return der


def rosen_hess(x):
    xp = array_namespace(x)
    x = xp_promote(x, force_floating=True, xp=xp)
    H = xpx.create_diagonal(-400 * x[:-1], offset=1, xp=xp) - xpx.create_diagonal(400 * x[:-1], offset=-1, xp=xp)
    diagonal = xp.zeros(x.shape[0], dtype=x.dtype)
    diagonal = xpx.at(diagonal)[0].set(1200 * x[0] ** 2 - 400 * x[1] + 2)
    diagonal = xpx.at(diagonal)[-1].set(200)
    diagonal = xpx.at(diagonal)[1:-1].set(202 + 1200 * x[1:-1] ** 2 - 400 * x[2:])
    return H + xpx.create_diagonal(diagonal, xp=xp)


def rosen_hess_prod(x, p):
    xp = array_namespace(x, p)
    x = xp_promote(x, force_floating=True, xp=xp)
    x = xpx.atleast_nd(x, ndim=1, xp=xp)
    p = xp.asarray(p, dtype=x.dtype)
    Hp = xp.zeros(x.shape[0], dtype=x.dtype)
    Hp[0] = (1200 * x[0] ** 2 - 400 * x[1] + 2) * p[0] - 400 * x[0] * p[1]
    Hp[1:-1] = -400 * x[:-2] * p[:-2] + (202 + 1200 * x[1:-1] ** 2 - 400 * x[2:]) * p[1:-1] - 400 * x[1:-1] * p[2:]
    Hp[-1] = -400 * x[-2] * p[-2] + 200 * p[-1]
    return Hp


def _wrap_scalar_function(function, args):
    ncalls = [0]
    if function is None:
        return (ncalls, None)

    def function_wrapper(x, *wrapper_args):
        ncalls[0] += 1
        fx = function(np.copy(x), *wrapper_args + args)
        if not np.isscalar(fx):
            _dt = getattr(fx, 'dtype', np.float64)
            try:
                fx = _dt.type(np.asarray(fx).item())
            except (TypeError, ValueError) as e:
                raise ValueError('The user-provided objective function must return a scalar value.') from e
        return fx
    return (ncalls, function_wrapper)


class _MaxFuncCallError(RuntimeError):
    pass


def _wrap_scalar_function_maxfun_validation(function, args, maxfun):
    ncalls = [0]
    if function is None:
        return (ncalls, None)

    def function_wrapper(x, *wrapper_args):
        if ncalls[0] >= maxfun:
            raise _MaxFuncCallError('Too many function calls')
        ncalls[0] += 1
        fx = function(np.copy(x), *wrapper_args + args)
        if not np.isscalar(fx):
            _dt = getattr(fx, 'dtype', np.dtype(np.float64))
            try:
                fx = _dt.type(np.asarray(fx).item())
            except (TypeError, ValueError) as e:
                raise ValueError('The user-provided objective function must return a scalar value.') from e
        return fx
    return (ncalls, function_wrapper)


def approx_fprime(xk, f, epsilon=_epsilon, *args):
    xk = np.asarray(xk, float)
    f0 = f(xk, *args)
    return approx_derivative(f, xk, method='2-point', abs_step=epsilon, args=args, f0=f0)


def check_grad(func, grad, x0, *args, epsilon=_epsilon, direction='all', rng=None):
    step = epsilon
    x0 = np.asarray(x0)

    def g(w, func, x0, v, *args):
        return func(x0 + w * v, *args)
    if direction == 'random':
        _grad = np.asanyarray(grad(x0, *args))
        if _grad.ndim > 1:
            raise ValueError("'random' can only be used with scalar valued func")
        rng_gen = check_random_state(rng)
        v = rng_gen.standard_normal(size=x0.shape)
        _args = (func, x0, v) + args
        _func = g
        vars = np.zeros((1,))
        analytical_grad = np.dot(_grad, v)
    elif direction == 'all':
        _args = args
        _func = func
        vars = x0
        analytical_grad = grad(x0, *args)
    else:
        raise ValueError(f'{direction} is not a valid string for ``direction`` argument')
    return np.sqrt(np.sum(np.abs((analytical_grad - approx_fprime(vars, _func, step, *_args)) ** 2)))


def approx_fhess_p(x0, p, fprime, epsilon, *args):
    f1 = fprime(*(x0,) + args)
    f2 = fprime(*(x0 + epsilon * p,) + args)
    return (f2 - f1) / epsilon


class _LineSearchError(RuntimeError):
    pass


def _line_search_wolfe12(f, fprime, xk, pk, gfk, old_fval, old_old_fval, **kwargs):
    extra_condition = kwargs.pop('extra_condition', None)
    ret = line_search_wolfe1(f, fprime, xk, pk, gfk, old_fval, old_old_fval, **kwargs)
    if ret[0] is not None and extra_condition is not None:
        xp1 = xk + ret[0] * pk
        if not extra_condition(ret[0], xp1, ret[3], ret[5]):
            ret = (None,)
    if ret[0] is None:
        with warnings.catch_warnings():
            warnings.simplefilter('ignore', LineSearchWarning)
            kwargs2 = {}
            for key in ('c1', 'c2', 'amax'):
                if key in kwargs:
                    kwargs2[key] = kwargs[key]
            ret = line_search_wolfe2(f, fprime, xk, pk, gfk, old_fval, old_old_fval, extra_condition=extra_condition, **kwargs2)
    if ret[0] is None:
        raise _LineSearchError()
    return ret


def _print_success_message_or_warn(warnflag, message, warntype=None):
    if not warnflag:
        print(message)
    else:
        warnings.warn(message, warntype or OptimizeWarning, stacklevel=3)


def _arr_to_scalar(x):
    return x.item() if isinstance(x, np.ndarray) else x


class NonlinearConstraint:

    def __init__(self, fun, lb, ub, jac='2-point', hess=None, keep_feasible=False, finite_diff_rel_step=None, finite_diff_jac_sparsity=None):
        if hess is None:
            hess = BFGS()
        self.fun = fun
        self.lb = lb
        self.ub = ub
        self.finite_diff_rel_step = finite_diff_rel_step
        self.finite_diff_jac_sparsity = finite_diff_jac_sparsity
        self.jac = jac
        self.hess = hess
        self.keep_feasible = keep_feasible


class LinearConstraint:

    def _input_validation(self):
        if self.A.ndim != 2:
            message = '`A` must have exactly two dimensions.'
            raise ValueError(message)
        try:
            shape = self.A.shape[0:1]
            self.lb = np.broadcast_to(self.lb, shape)
            self.ub = np.broadcast_to(self.ub, shape)
            self.keep_feasible = np.broadcast_to(self.keep_feasible, shape)
        except ValueError:
            message = '`lb`, `ub`, and `keep_feasible` must be broadcastable to shape `A.shape[0:1]`'
            raise ValueError(message)

    def __init__(self, A, lb=-np.inf, ub=np.inf, keep_feasible=False):
        if not issparse(A):
            with catch_warnings():
                simplefilter('error')
                self.A = np.atleast_2d(A).astype(np.float64)
        else:
            self.A = A
        if issparse(lb) or issparse(ub):
            raise ValueError('Constraint limits must be dense arrays.')
        self.lb = np.atleast_1d(lb).astype(np.float64)
        self.ub = np.atleast_1d(ub).astype(np.float64)
        if issparse(keep_feasible):
            raise ValueError('`keep_feasible` must be a dense array.')
        self.keep_feasible = np.atleast_1d(keep_feasible).astype(bool)
        self._input_validation()

    def residual(self, x):
        return (self.A @ x - self.lb, self.ub - self.A @ x)


class Bounds:

    def _input_validation(self):
        if self.lb.size == 0 or self.ub.size == 0:
            raise ValueError('`lb` and `ub` must be non-empty.')
        try:
            res = np.broadcast_arrays(self.lb, self.ub, self.keep_feasible)
            self.lb, self.ub, self.keep_feasible = res
        except ValueError:
            message = '`lb`, `ub`, and `keep_feasible` must be broadcastable.'
            raise ValueError(message)

    def __init__(self, lb=-np.inf, ub=np.inf, keep_feasible=False):
        if issparse(lb) or issparse(ub):
            raise ValueError('Lower and upper bounds must be dense arrays.')
        self.lb = np.atleast_1d(lb)
        self.ub = np.atleast_1d(ub)
        if issparse(keep_feasible):
            raise ValueError('`keep_feasible` must be a dense array.')
        self.keep_feasible = np.atleast_1d(keep_feasible).astype(bool)
        self._input_validation()

    def __repr__(self):
        start = f'{type(self).__name__}({self.lb!r}, {self.ub!r}'
        if np.any(self.keep_feasible):
            end = f', keep_feasible={self.keep_feasible!r})'
        else:
            end = ')'
        return start + end

    def residual(self, x):
        return (x - self.lb, self.ub - x)


class PreparedConstraint:

    def __init__(self, constraint, x0, sparse_jacobian=None, finite_diff_bounds=(-np.inf, np.inf)):
        if isinstance(constraint, NonlinearConstraint):
            fun = VectorFunction(constraint.fun, x0, constraint.jac, constraint.hess, constraint.finite_diff_rel_step, constraint.finite_diff_jac_sparsity, finite_diff_bounds, sparse_jacobian)
        elif isinstance(constraint, LinearConstraint):
            fun = LinearVectorFunction(constraint.A, x0, sparse_jacobian)
        elif isinstance(constraint, Bounds):
            fun = IdentityVectorFunction(x0, sparse_jacobian)
        else:
            raise ValueError('`constraint` of an unknown type is passed.')
        m = fun.m
        lb = np.asarray(constraint.lb, dtype=float)
        ub = np.asarray(constraint.ub, dtype=float)
        keep_feasible = np.asarray(constraint.keep_feasible, dtype=bool)
        lb = np.broadcast_to(lb, m)
        ub = np.broadcast_to(ub, m)
        keep_feasible = np.broadcast_to(keep_feasible, m)
        if keep_feasible.shape != (m,):
            raise ValueError('`keep_feasible` has a wrong shape.')
        mask = keep_feasible & (lb != ub)
        f0 = fun.f
        if np.any(f0[mask] < lb[mask]) or np.any(f0[mask] > ub[mask]):
            raise ValueError('`x0` is infeasible with respect to some inequality constraint with `keep_feasible` set to True.')
        self.fun = fun
        self.bounds = (lb, ub)
        self.keep_feasible = keep_feasible

    def violation(self, x):
        with catch_warnings():
            filterwarnings('ignore', 'delta_grad', UserWarning)
            ev = self.fun.fun(np.asarray(x))
        excess_lb = np.maximum(self.bounds[0] - ev, 0)
        excess_ub = np.maximum(ev - self.bounds[1], 0)
        return excess_lb + excess_ub


def new_bounds_to_old(lb, ub, n):
    lb = np.broadcast_to(lb, n)
    ub = np.broadcast_to(ub, n)
    lb = [float(x) if x > -np.inf else None for x in lb]
    ub = [float(x) if x < np.inf else None for x in ub]
    return list(zip(lb, ub))


def old_bound_to_new(bounds):
    lb, ub = zip(*bounds)
    lb = np.array([float(_arr_to_scalar(x)) if x is not None else -np.inf for x in lb])
    ub = np.array([float(_arr_to_scalar(x)) if x is not None else np.inf for x in ub])
    return (lb, ub)


def strict_bounds(lb, ub, keep_feasible, n_vars):
    strict_lb = np.resize(lb, n_vars).astype(float)
    strict_ub = np.resize(ub, n_vars).astype(float)
    keep_feasible = np.resize(keep_feasible, n_vars)
    strict_lb[~keep_feasible] = -np.inf
    strict_ub[~keep_feasible] = np.inf
    return (strict_lb, strict_ub)


def new_constraint_to_old(con, x0):
    if isinstance(con, NonlinearConstraint):
        if con.finite_diff_jac_sparsity is not None or con.finite_diff_rel_step is not None or (not isinstance(con.hess, BFGS)) or con.keep_feasible:
            warn('Constraint options `finite_diff_jac_sparsity`, `finite_diff_rel_step`, `keep_feasible`, and `hess`are ignored by this method.', OptimizeWarning, stacklevel=3)
        fun = con.fun
        if callable(con.jac):
            jac = con.jac
        else:
            jac = None
    else:
        if np.any(con.keep_feasible):
            warn('Constraint option `keep_feasible` is ignored by this method.', OptimizeWarning, stacklevel=3)
        A = con.A
        if issparse(A):
            A = A.toarray()

        def fun(x):
            return np.dot(A, x)

        def jac(x):
            return A
    pcon = PreparedConstraint(con, x0)
    lb, ub = pcon.bounds
    i_eq = lb == ub
    i_bound_below = np.logical_xor(lb != -np.inf, i_eq)
    i_bound_above = np.logical_xor(ub != np.inf, i_eq)
    i_unbounded = np.logical_and(lb == -np.inf, ub == np.inf)
    if np.any(i_unbounded):
        warn('At least one constraint is unbounded above and below. Such constraints are ignored.', OptimizeWarning, stacklevel=3)
    ceq = []
    if np.any(i_eq):

        def f_eq(x):
            y = np.array(fun(x)).flatten()
            return y[i_eq] - lb[i_eq]
        ceq = [{'type': 'eq', 'fun': f_eq}]
        if jac is not None:

            def j_eq(x):
                dy = jac(x)
                if issparse(dy):
                    dy = dy.toarray()
                dy = np.atleast_2d(dy)
                return dy[i_eq, :]
            ceq[0]['jac'] = j_eq
    cineq = []
    n_bound_below = np.sum(i_bound_below)
    n_bound_above = np.sum(i_bound_above)
    if n_bound_below + n_bound_above:

        def f_ineq(x):
            y = np.zeros(n_bound_below + n_bound_above)
            y_all = np.array(fun(x)).flatten()
            y[:n_bound_below] = y_all[i_bound_below] - lb[i_bound_below]
            y[n_bound_below:] = -(y_all[i_bound_above] - ub[i_bound_above])
            return y
        cineq = [{'type': 'ineq', 'fun': f_ineq}]
        if jac is not None:

            def j_ineq(x):
                dy = np.zeros((n_bound_below + n_bound_above, len(x0)))
                dy_all = jac(x)
                if issparse(dy_all):
                    dy_all = dy_all.toarray()
                dy_all = np.atleast_2d(dy_all)
                dy[:n_bound_below, :] = dy_all[i_bound_below]
                dy[n_bound_below:, :] = -dy_all[i_bound_above]
                return dy
            cineq[0]['jac'] = j_ineq
    old_constraints = ceq + cineq
    if len(old_constraints) > 1:
        warn('Equality and inequality constraints are specified in the same element of the constraint list. For efficient use with this method, equality and inequality constraints should be specified in separate elements of the constraint list. ', OptimizeWarning, stacklevel=3)
    return old_constraints


def old_constraint_to_new(ic, con):
    try:
        ctype = con['type'].lower()
    except KeyError as e:
        raise KeyError(f'Constraint {ic} has no type defined.') from e
    except TypeError as e:
        raise TypeError('Constraints must be a sequence of dictionaries.') from e
    except AttributeError as e:
        raise TypeError("Constraint's type must be a string.") from e
    else:
        if ctype not in ['eq', 'ineq']:
            raise ValueError(f"Unknown constraint type '{con['type']}'.")
    if 'fun' not in con:
        raise ValueError(f'Constraint {ic} has no function defined.')
    lb = 0
    if ctype == 'eq':
        ub = 0
    else:
        ub = np.inf
    jac = '2-point'
    if 'args' in con:
        args = con['args']

        def fun(x):
            return con['fun'](x, *args)
        if 'jac' in con:

            def jac(x):
                return con['jac'](x, *args)
    else:
        fun = con['fun']
        if 'jac' in con:
            jac = con['jac']
    return NonlinearConstraint(fun, lb, ub, jac)
