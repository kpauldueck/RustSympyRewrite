# Copied from SciPy 1.18.1 by oracle/gen_tables_scipy_sources.py. Do not edit.
# Copyright (c) 2001-2002 Enthought, Inc. 2003, SciPy Developers; the licence
# is in crates/rsympy-scipy/LICENSE-SCIPY.
# From: optimize/_trustregion, optimize/_trustregion_dogleg, optimize/_trustregion_ncg
import numpy as np
import math
import warnings
from scipy._copied.shared import cho_factor, cho_solve, norm
from scipy._copied.util import _call_callback_maybe_halt
from scipy._copied.hessians import HessianUpdateStrategy
from scipy._copied.functions import FD_METHODS
from scipy._copied.result import OptimizeResult, _check_unknown_options, _prepare_scalar_function, _status_message


def _wrap_function(function, args):
    ncalls = [0]
    if function is None:
        return (ncalls, None)

    def function_wrapper(x, *wrapper_args):
        ncalls[0] += 1
        return function(np.copy(x), *wrapper_args + args)
    return (ncalls, function_wrapper)


class BaseQuadraticSubproblem:

    def __init__(self, x, fun, jac, hess=None, hessp=None):
        self._x = x
        self._f = None
        self._g = None
        self._h = None
        self._g_mag = None
        self._cauchy_point = None
        self._newton_point = None
        self._fun = fun
        self._jac = jac
        self._hess = hess
        self._hessp = hessp

    def __call__(self, p):
        return self.fun + np.dot(self.jac, p) + 0.5 * np.dot(p, self.hessp(p))

    @property
    def fun(self):
        if self._f is None:
            self._f = self._fun(self._x)
        return self._f

    @property
    def jac(self):
        if self._g is None:
            self._g = self._jac(self._x)
        return self._g

    @property
    def hess(self):
        if self._h is None:
            self._h = self._hess(self._x)
        return self._h

    def hessp(self, p):
        if self._hessp is not None:
            return self._hessp(self._x, p)
        else:
            return np.dot(self.hess, p)

    @property
    def jac_mag(self):
        if self._g_mag is None:
            self._g_mag = norm(self.jac)
        return self._g_mag

    def get_boundaries_intersections(self, z, d, trust_radius):
        a = np.dot(d, d)
        b = 2 * np.dot(z, d)
        c = np.dot(z, z) - trust_radius ** 2
        sqrt_discriminant = math.sqrt(b * b - 4 * a * c)
        aux = b + math.copysign(sqrt_discriminant, b)
        ta = -aux / (2 * a)
        tb = -2 * c / aux
        return sorted([ta, tb])

    def solve(self, trust_radius, /):
        raise NotImplementedError('The solve method should be implemented by the child class')


def _minimize_trust_region(fun, x0, args=(), jac=None, hess=None, hessp=None, subproblem=None, initial_trust_radius=1.0, max_trust_radius=1000.0, eta=0.15, gtol=0.0001, maxiter=None, disp=False, return_all=False, callback=None, inexact=True, workers=None, subproblem_maxiter=None, **unknown_options):
    _check_unknown_options(unknown_options)
    if jac is None:
        raise ValueError('Jacobian is currently required for trust-region methods')
    if hess is None and hessp is None:
        raise ValueError('Either the Hessian or the Hessian-vector product is currently required for trust-region methods')
    if subproblem is None:
        raise ValueError('A subproblem solving strategy is required for trust-region methods')
    if not 0 <= eta < 0.25:
        raise Exception('invalid acceptance stringency')
    if max_trust_radius <= 0:
        raise Exception('the max trust radius must be positive')
    if initial_trust_radius <= 0:
        raise ValueError('the initial trust radius must be positive')
    if initial_trust_radius >= max_trust_radius:
        raise ValueError('the initial trust radius must be less than the max trust radius')
    x0 = np.asarray(x0).flatten()
    sf = _prepare_scalar_function(fun, x0, jac=jac, hess=hess, args=args, workers=workers)
    fun = sf.fun
    jac = sf.grad
    if callable(hess):
        hess = sf.hess
    elif callable(hessp):
        pass
    elif hess in FD_METHODS or isinstance(hess, HessianUpdateStrategy):
        hess = None

        def hessp(x, p, *args):
            return sf.hess(x).dot(p)
    else:
        raise ValueError('Either the Hessian or the Hessian-vector product is currently required for trust-region methods')
    nhessp, hessp = _wrap_function(hessp, args)
    if maxiter is None:
        maxiter = len(x0) * 200
    warnflag = 0
    trust_radius = initial_trust_radius
    x = x0
    if return_all:
        allvecs = [x]
    subproblem_init_kw = {}
    if hasattr(subproblem, 'MAXITER_DEFAULT'):
        subproblem_init_kw['maxiter'] = subproblem_maxiter
    m = subproblem(x, fun, jac, hess, hessp, **subproblem_init_kw)
    k = 0
    while m.jac_mag >= gtol:
        try:
            p, hits_boundary = m.solve(trust_radius)
        except np.linalg.LinAlgError:
            warnflag = 3
            break
        predicted_value = m(p)
        x_proposed = x + p
        m_proposed = subproblem(x_proposed, fun, jac, hess, hessp, **subproblem_init_kw)
        actual_reduction = m.fun - m_proposed.fun
        predicted_reduction = m.fun - predicted_value
        if predicted_reduction <= 0:
            warnflag = 2
            break
        rho = actual_reduction / predicted_reduction
        if rho < 0.25:
            trust_radius *= 0.25
        elif rho > 0.75 and hits_boundary:
            trust_radius = min(2 * trust_radius, max_trust_radius)
        if rho > eta:
            x = x_proposed
            m = m_proposed
        if return_all:
            allvecs.append(np.copy(x))
        k += 1
        intermediate_result = OptimizeResult(x=x, fun=m.fun)
        if _call_callback_maybe_halt(callback, intermediate_result):
            break
        if m.jac_mag < gtol:
            warnflag = 0
            break
        if k >= maxiter:
            warnflag = 1
            break
    status_messages = (_status_message['success'], _status_message['maxiter'], 'A bad approximation caused failure to predict improvement.', 'A linalg error occurred, such as a non-psd Hessian.')
    if disp:
        if warnflag == 0:
            print(status_messages[warnflag])
        else:
            warnings.warn(status_messages[warnflag], RuntimeWarning, stacklevel=3)
        print(f'         Current function value: {m.fun:f}')
        print(f'         Iterations: {k:d}')
        print(f'         Function evaluations: {sf.nfev:d}')
        print(f'         Gradient evaluations: {sf.ngev:d}')
        print(f'         Hessian evaluations: {sf.nhev + nhessp[0]:d}')
    result = OptimizeResult(x=x, success=warnflag == 0, status=warnflag, fun=m.fun, jac=m.jac, nfev=sf.nfev, njev=sf.ngev, nhev=sf.nhev + nhessp[0], nit=k, message=status_messages[warnflag])
    if hess is not None:
        result['hess'] = m.hess
    if return_all:
        result['allvecs'] = allvecs
    return result


def _minimize_dogleg(fun, x0, args=(), jac=None, hess=None, **trust_region_options):
    if jac is None:
        raise ValueError('Jacobian is required for dogleg minimization')
    if not callable(hess):
        raise ValueError('Hessian is required for dogleg minimization')
    return _minimize_trust_region(fun, x0, args=args, jac=jac, hess=hess, subproblem=DoglegSubproblem, **trust_region_options)


class DoglegSubproblem(BaseQuadraticSubproblem):

    def cauchy_point(self):
        if self._cauchy_point is None:
            g = self.jac
            Bg = self.hessp(g)
            self._cauchy_point = -(np.dot(g, g) / np.dot(g, Bg)) * g
        return self._cauchy_point

    def newton_point(self):
        if self._newton_point is None:
            g = self.jac
            B = self.hess
            cho_info = cho_factor(B)
            self._newton_point = -cho_solve(cho_info, g)
        return self._newton_point

    def solve(self, trust_radius):
        p_best = self.newton_point()
        if norm(p_best) < trust_radius:
            hits_boundary = False
            return (p_best, hits_boundary)
        p_u = self.cauchy_point()
        p_u_norm = norm(p_u)
        if p_u_norm >= trust_radius:
            p_boundary = p_u * (trust_radius / p_u_norm)
            hits_boundary = True
            return (p_boundary, hits_boundary)
        _, tb = self.get_boundaries_intersections(p_u, p_best - p_u, trust_radius)
        p_boundary = p_u + tb * (p_best - p_u)
        hits_boundary = True
        return (p_boundary, hits_boundary)


def _minimize_trust_ncg(fun, x0, args=(), jac=None, hess=None, hessp=None, **trust_region_options):
    if jac is None:
        raise ValueError('Jacobian is required for Newton-CG trust-region minimization')
    if hess is None and hessp is None:
        raise ValueError('Either the Hessian or the Hessian-vector product is required for Newton-CG trust-region minimization')
    return _minimize_trust_region(fun, x0, args=args, jac=jac, hess=hess, hessp=hessp, subproblem=CGSteihaugSubproblem, **trust_region_options)


class CGSteihaugSubproblem(BaseQuadraticSubproblem):

    def solve(self, trust_radius):
        p_origin = np.zeros_like(self.jac)
        tolerance = min(0.5, math.sqrt(self.jac_mag)) * self.jac_mag
        if self.jac_mag < tolerance:
            hits_boundary = False
            return (p_origin, hits_boundary)
        z = p_origin
        r = self.jac
        d = -r
        while True:
            Bd = self.hessp(d)
            dBd = np.dot(d, Bd)
            if dBd <= 0:
                ta, tb = self.get_boundaries_intersections(z, d, trust_radius)
                pa = z + ta * d
                pb = z + tb * d
                if self(pa) < self(pb):
                    p_boundary = pa
                else:
                    p_boundary = pb
                hits_boundary = True
                return (p_boundary, hits_boundary)
            r_squared = np.dot(r, r)
            alpha = r_squared / dBd
            z_next = z + alpha * d
            if norm(z_next) >= trust_radius:
                ta, tb = self.get_boundaries_intersections(z, d, trust_radius)
                p_boundary = z + tb * d
                hits_boundary = True
                return (p_boundary, hits_boundary)
            r_next = r + alpha * Bd
            r_next_squared = np.dot(r_next, r_next)
            if math.sqrt(r_next_squared) < tolerance:
                hits_boundary = False
                return (z_next, hits_boundary)
            beta_next = r_next_squared / r_squared
            d_next = -r_next + beta_next * d
            z = z_next
            r = r_next
            d = d_next
