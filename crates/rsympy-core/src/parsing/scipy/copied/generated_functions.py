# Copied from SciPy 1.18.1 by oracle/gen_tables_scipy_sources.py. Do not edit.
# Copyright (c) 2001-2002 Enthought, Inc. 2003, SciPy Developers; the licence
# is in crates/rsympy-scipy/LICENSE-SCIPY.
# From: optimize/_differentiable_functions
import numpy as np
from collections import namedtuple
from scipy._copied.shared import LinearOperator, _ScalarFunctionWrapper, array_namespace, group_columns, sps, xp_copy, xpx
from scipy._copied.hessians import HessianUpdateStrategy
from scipy._copied.numdiff import approx_derivative


FD_METHODS = ('2-point', '3-point', 'cs')


class _ScalarGradWrapper:

    def __init__(self, grad, fun=None, args=None, finite_diff_options=None):
        self.fun = fun
        self.grad = grad
        self.args = [] if args is None else args
        self.finite_diff_options = finite_diff_options
        self.ngev = 0
        self.nfev = 0

    def __call__(self, x, f0=None, **kwds):
        if callable(self.grad):
            g = np.atleast_1d(self.grad(np.copy(x), *self.args))
        elif self.grad in FD_METHODS:
            g, dct = approx_derivative(self.fun, x, f0=f0, **self.finite_diff_options)
            self.nfev += dct['nfev']
        self.ngev += 1
        return g


class _ScalarHessWrapper:

    def __init__(self, hess, x0=None, grad=None, args=None, finite_diff_options=None):
        self.hess = hess
        self.grad = grad
        self.args = [] if args is None else args
        self.finite_diff_options = finite_diff_options
        self.ngev = 0
        self.nhev = 0
        self.H = None
        self._hess_func = None
        if callable(hess):
            self.H = hess(np.copy(x0), *args)
            self.nhev += 1
            if sps.issparse(self.H):
                self._hess_func = 'sparse_callable'
                self.H = sps.csr_array(self.H)
            elif isinstance(self.H, LinearOperator):
                self._hess_func = 'linearoperator_callable'
            else:
                self._hess_func = 'dense_callable'
                self.H = np.atleast_2d(np.asarray(self.H))
        elif hess in FD_METHODS:
            self._hess_func = 'fd_hess'

    def __call__(self, x, f0=None, **kwds):
        match self._hess_func:
            case 'sparse_callable':
                _h = self._sparse_callable
            case 'linearoperator_callable':
                _h = self._linearoperator_callable
            case 'dense_callable':
                _h = self._dense_callable
            case 'fd_hess':
                _h = self._fd_hess
        return _h(np.copy(x), f0=f0)

    def _fd_hess(self, x, f0=None, **kwds):
        self.H, dct = approx_derivative(self.grad, x, f0=f0, **self.finite_diff_options)
        self.ngev += dct['nfev']
        return self.H

    def _sparse_callable(self, x, **kwds):
        self.nhev += 1
        self.H = sps.csr_array(self.hess(x, *self.args))
        return self.H

    def _dense_callable(self, x, **kwds):
        self.nhev += 1
        self.H = np.atleast_2d(np.asarray(self.hess(x, *self.args)))
        return self.H

    def _linearoperator_callable(self, x, **kwds):
        self.nhev += 1
        self.H = self.hess(x, *self.args)
        return self.H


class ScalarFunction:

    def __init__(self, fun, x0, args, grad, hess, finite_diff_rel_step=None, finite_diff_bounds=(-np.inf, np.inf), epsilon=None, workers=None):
        if not callable(grad) and grad not in FD_METHODS:
            raise ValueError(f'`grad` must be either callable or one of {FD_METHODS}.')
        if not (callable(hess) or hess in FD_METHODS or isinstance(hess, HessianUpdateStrategy)):
            raise ValueError(f'`hess` must be either callable, HessianUpdateStrategy or one of {FD_METHODS}.')
        if grad in FD_METHODS and hess in FD_METHODS:
            raise ValueError('Whenever the gradient is estimated via finite-differences, we require the Hessian to be estimated using one of the quasi-Newton strategies.')
        self.xp = xp = array_namespace(x0)
        _x = xpx.atleast_nd(xp.asarray(x0), ndim=1, xp=xp)
        _dtype = xp.float64
        if xp.isdtype(_x.dtype, 'real floating'):
            _dtype = _x.dtype
        self._wrapped_fun = _ScalarFunctionWrapper(fun, args)
        self._orig_fun = fun
        self._orig_grad = grad
        self._orig_hess = hess
        self._args = args
        self.x = xp.astype(_x, _dtype)
        self.x_dtype = _dtype
        self.n = self.x.size
        self.f_updated = False
        self.g_updated = False
        self.H_updated = False
        self._lowest_x = None
        self._lowest_f = np.inf
        workers = workers or map
        finite_diff_options = {}
        if grad in FD_METHODS:
            finite_diff_options['method'] = grad
            finite_diff_options['rel_step'] = finite_diff_rel_step
            finite_diff_options['abs_step'] = epsilon
            finite_diff_options['bounds'] = finite_diff_bounds
            finite_diff_options['workers'] = workers
            finite_diff_options['full_output'] = True
        if hess in FD_METHODS:
            finite_diff_options['method'] = hess
            finite_diff_options['rel_step'] = finite_diff_rel_step
            finite_diff_options['abs_step'] = epsilon
            finite_diff_options['as_linear_operator'] = True
            finite_diff_options['workers'] = workers
            finite_diff_options['full_output'] = True
        self._nfev = 0
        self._update_fun()
        self._wrapped_grad = _ScalarGradWrapper(grad, fun=self._wrapped_fun, args=args, finite_diff_options=finite_diff_options)
        self._update_grad()
        if isinstance(hess, HessianUpdateStrategy):
            self.H = hess
            self.H.initialize(self.n, 'hess')
            self.H_updated = True
            self.x_prev = None
            self.g_prev = None
            _FakeCounter = namedtuple('_FakeCounter', ['ngev', 'nhev'])
            self._wrapped_hess = _FakeCounter(ngev=0, nhev=0)
        elif callable(hess):
            self._wrapped_hess = _ScalarHessWrapper(hess, x0=x0, args=args, finite_diff_options=finite_diff_options)
            self.H = self._wrapped_hess.H
            self.H_updated = True
        elif hess in FD_METHODS:
            self._wrapped_hess = _ScalarHessWrapper(hess, x0=x0, args=args, grad=self._wrapped_grad, finite_diff_options=finite_diff_options)
            self._update_grad()
            self.H = self._wrapped_hess(self.x, f0=self.g)
            self.H_updated = True

    @property
    def nfev(self):
        return self._nfev + self._wrapped_grad.nfev

    @property
    def ngev(self):
        return self._wrapped_grad.ngev

    @property
    def nhev(self):
        return self._wrapped_hess.nhev

    def _update_x(self, x):
        if isinstance(self._orig_hess, HessianUpdateStrategy):
            self._update_grad()
            self.x_prev = self.x
            self.g_prev = self.g
            _x = xpx.atleast_nd(self.xp.asarray(x), ndim=1, xp=self.xp)
            self.x = self.xp.astype(_x, self.x_dtype)
            self.f_updated = False
            self.g_updated = False
            self.H_updated = False
            self._update_hess()
        else:
            _x = xpx.atleast_nd(self.xp.asarray(x), ndim=1, xp=self.xp)
            self.x = self.xp.astype(_x, self.x_dtype)
            self.f_updated = False
            self.g_updated = False
            self.H_updated = False

    def _update_fun(self):
        if not self.f_updated:
            fx = self._wrapped_fun(self.x)
            self._nfev += 1
            if fx < self._lowest_f:
                self._lowest_x = self.x
                self._lowest_f = fx
            self.f = fx
            self.f_updated = True

    def _update_grad(self):
        if not self.g_updated:
            if self._orig_grad in FD_METHODS:
                self._update_fun()
            self.g = self._wrapped_grad(self.x, f0=self.f)
            self.g_updated = True

    def _update_hess(self):
        if not self.H_updated:
            if self._orig_hess in FD_METHODS:
                self._update_grad()
                self.H = self._wrapped_hess(self.x, f0=self.g)
            elif isinstance(self._orig_hess, HessianUpdateStrategy):
                self._update_grad()
                self.H.update(self.x - self.x_prev, self.g - self.g_prev)
            else:
                self.H = self._wrapped_hess(self.x)
            self.H_updated = True

    def fun(self, x):
        if not np.array_equal(x, self.x):
            self._update_x(x)
        self._update_fun()
        return self.f

    def grad(self, x):
        if not np.array_equal(x, self.x):
            self._update_x(x)
        self._update_grad()
        return self.g

    def hess(self, x):
        if not np.array_equal(x, self.x):
            self._update_x(x)
        self._update_hess()
        return self.H

    def fun_and_grad(self, x):
        if not np.array_equal(x, self.x):
            self._update_x(x)
        self._update_fun()
        self._update_grad()
        return (self.f, self.g)


class _VectorFunWrapper:

    def __init__(self, fun):
        self.fun = fun
        self.nfev = 0

    def __call__(self, x):
        self.nfev += 1
        return np.atleast_1d(self.fun(x))


class _VectorJacWrapper:

    def __init__(self, jac, fun=None, finite_diff_options=None, sparse_jacobian=None):
        self.fun = fun
        self.jac = jac
        self.finite_diff_options = finite_diff_options
        self.sparse_jacobian = sparse_jacobian
        self.njev = 0
        self.nfev = 0

    def __call__(self, x, f0=None, **kwds):
        if callable(self.jac):
            J = self.jac(x)
            self.njev += 1
        elif self.jac in FD_METHODS:
            J, dct = approx_derivative(self.fun, x, f0=f0, **self.finite_diff_options)
            self.nfev += dct['nfev']
        if self.sparse_jacobian:
            return sps.csr_array(J)
        elif sps.issparse(J):
            return J.toarray()
        elif isinstance(J, LinearOperator):
            return J
        else:
            return np.atleast_2d(J)


class _VectorHessWrapper:

    def __init__(self, hess, jac=None, finite_diff_options=None):
        self.jac = jac
        self.hess = hess
        self.finite_diff_options = finite_diff_options
        self.nhev = 0
        self.njev = 0

    def __call__(self, x, v, J0=None, **kwds):
        if callable(self.hess):
            self.nhev += 1
            return self._callable_hess(x, v)
        elif self.hess in FD_METHODS:
            return self._fd_hess(x, v, J0=J0)

    def _fd_hess(self, x, v, J0=None):
        if J0 is None:
            J0 = self.jac(x)
            self.njev += 1
        H = approx_derivative(self.jac_dot_v, x, f0=J0.T.dot(v), args=(v,), **self.finite_diff_options)
        return H

    def jac_dot_v(self, x, v):
        self.njev += 1
        return self.jac(x).T.dot(v)

    def _callable_hess(self, x, v):
        H = self.hess(x, v)
        if sps.issparse(H):
            return sps.csr_array(H)
        elif isinstance(H, LinearOperator):
            return H
        else:
            return np.atleast_2d(np.asarray(H))


class VectorFunction:

    def __init__(self, fun, x0, jac, hess, finite_diff_rel_step=None, finite_diff_jac_sparsity=None, finite_diff_bounds=(-np.inf, np.inf), sparse_jacobian=None, workers=None):
        if not callable(jac) and jac not in FD_METHODS:
            raise ValueError(f'`jac` must be either callable or one of {FD_METHODS}.')
        if not (callable(hess) or hess in FD_METHODS or isinstance(hess, HessianUpdateStrategy)):
            raise ValueError(f'`hess` must be either callable,HessianUpdateStrategy or one of {FD_METHODS}.')
        if jac in FD_METHODS and hess in FD_METHODS:
            raise ValueError('Whenever the Jacobian is estimated via finite-differences, we require the Hessian to be estimated using one of the quasi-Newton strategies.')
        self.xp = xp = array_namespace(x0)
        _x = xpx.atleast_nd(xp.asarray(x0), ndim=1, xp=xp)
        _dtype = xp.float64
        if xp.isdtype(_x.dtype, 'real floating'):
            _dtype = _x.dtype
        self._orig_fun = fun
        self._orig_jac = jac
        self._orig_hess = hess
        self.x = xp.astype(_x, _dtype)
        self.x_dtype = _dtype
        self.n = self.x.size
        self._nfev = 0
        self._njev = 0
        self._nhev = 0
        self.f_updated = False
        self.J_updated = False
        self.H_updated = False
        workers = workers or map
        finite_diff_options = {}
        if jac in FD_METHODS:
            finite_diff_options['method'] = jac
            finite_diff_options['rel_step'] = finite_diff_rel_step
            if finite_diff_jac_sparsity is not None:
                sparsity_groups = group_columns(finite_diff_jac_sparsity)
                finite_diff_options['sparsity'] = (finite_diff_jac_sparsity, sparsity_groups)
            finite_diff_options['bounds'] = finite_diff_bounds
            finite_diff_options['workers'] = workers
            finite_diff_options['full_output'] = True
            self.x_diff = np.copy(self.x)
        if hess in FD_METHODS:
            finite_diff_options['method'] = hess
            finite_diff_options['rel_step'] = finite_diff_rel_step
            finite_diff_options['as_linear_operator'] = True
            self.x_diff = np.copy(self.x)
        if jac in FD_METHODS and hess in FD_METHODS:
            raise ValueError('Whenever the Jacobian is estimated via finite-differences, we require the Hessian to be estimated using one of the quasi-Newton strategies.')
        self.fun_wrapped = _VectorFunWrapper(fun)
        self._update_fun()
        self.v = np.zeros_like(self.f)
        self.m = self.v.size
        if callable(jac):
            self.J = jac(xp_copy(self.x))
            self.J_updated = True
            self._njev += 1
        elif jac in FD_METHODS:
            self.J, dct = approx_derivative(self.fun_wrapped, self.x, f0=self.f, **finite_diff_options)
            self.J_updated = True
            self._nfev += dct['nfev']
        self.sparse_jacobian = False
        if sparse_jacobian or (sparse_jacobian is None and sps.issparse(self.J)):
            self.J = sps.csr_array(self.J)
            self.sparse_jacobian = True
        elif sps.issparse(self.J):
            self.J = self.J.toarray()
        elif isinstance(self.J, LinearOperator):
            pass
        else:
            self.J = np.atleast_2d(self.J)
        self.jac_wrapped = _VectorJacWrapper(jac, fun=self.fun_wrapped, finite_diff_options=finite_diff_options, sparse_jacobian=self.sparse_jacobian)
        self.hess_wrapped = _VectorHessWrapper(hess, jac=self.jac_wrapped, finite_diff_options=finite_diff_options)
        if callable(hess) or hess in FD_METHODS:
            self.H = self.hess_wrapped(xp_copy(self.x), self.v, J0=self.J)
            self.H_updated = True
            if callable(hess):
                self._nhev += 1
        elif isinstance(hess, HessianUpdateStrategy):
            self.H = hess
            self.H.initialize(self.n, 'hess')
            self.H_updated = True
            self.x_prev = None
            self.J_prev = None

    @property
    def nfev(self):
        return self._nfev + self.jac_wrapped.nfev

    @property
    def njev(self):
        return self._njev + self.hess_wrapped.njev

    @property
    def nhev(self):
        return self._nhev

    def _update_v(self, v):
        if not np.array_equal(v, self.v):
            self.v = v
            self.H_updated = False

    def _update_x(self, x):
        if not np.array_equal(x, self.x):
            if isinstance(self._orig_hess, HessianUpdateStrategy):
                self._update_jac()
                self.x_prev = self.x
                self.J_prev = self.J
                _x = xpx.atleast_nd(self.xp.asarray(x), ndim=1, xp=self.xp)
                self.x = self.xp.astype(_x, self.x_dtype)
                self.f_updated = False
                self.J_updated = False
                self.H_updated = False
                self._update_hess()
            else:
                _x = xpx.atleast_nd(self.xp.asarray(x), ndim=1, xp=self.xp)
                self.x = self.xp.astype(_x, self.x_dtype)
                self.f_updated = False
                self.J_updated = False
                self.H_updated = False

    def _update_fun(self):
        if not self.f_updated:
            self.f = self.fun_wrapped(xp_copy(self.x))
            self._nfev += 1
            self.f_updated = True

    def _update_jac(self):
        if not self.J_updated:
            if self._orig_jac in FD_METHODS:
                self._update_fun()
            else:
                self._njev += 1
            self.J = self.jac_wrapped(xp_copy(self.x), f0=self.f)
            self.J_updated = True

    def _update_hess(self):
        if not self.H_updated:
            if callable(self._orig_hess):
                self.H = self.hess_wrapped(xp_copy(self.x), self.v)
                self._nhev += 1
            elif self._orig_hess in FD_METHODS:
                self._update_jac()
                self.H = self.hess_wrapped(xp_copy(self.x), self.v, J0=self.J)
            elif isinstance(self._orig_hess, HessianUpdateStrategy):
                self._update_jac()
                if self.x_prev is not None and self.J_prev is not None:
                    delta_x = self.x - self.x_prev
                    delta_g = self.J.T.dot(self.v) - self.J_prev.T.dot(self.v)
                    self.H.update(delta_x, delta_g)
            self.H_updated = True

    def fun(self, x):
        self._update_x(x)
        self._update_fun()
        return xp_copy(self.f)

    def jac(self, x):
        self._update_x(x)
        self._update_jac()
        if hasattr(self.J, 'astype'):
            return self.J.astype(self.J.dtype)
        return self.J

    def hess(self, x, v):
        self._update_v(v)
        self._update_x(x)
        self._update_hess()
        if hasattr(self.H, 'astype'):
            return self.H.astype(self.H.dtype)
        return self.H


class LinearVectorFunction:

    def __init__(self, A, x0, sparse_jacobian):
        if sparse_jacobian or (sparse_jacobian is None and sps.issparse(A)):
            self.J = sps.csr_array(A)
            self.sparse_jacobian = True
        elif sps.issparse(A):
            self.J = A.toarray()
            self.sparse_jacobian = False
        else:
            self.J = np.atleast_2d(np.asarray(A))
            self.sparse_jacobian = False
        self.m, self.n = self.J.shape
        self.xp = xp = array_namespace(x0)
        _x = xpx.atleast_nd(xp.asarray(x0), ndim=1, xp=xp)
        _dtype = xp.float64
        if xp.isdtype(_x.dtype, 'real floating'):
            _dtype = _x.dtype
        self.x = xp.astype(_x, _dtype)
        self.x_dtype = _dtype
        self.f = self.J.dot(self.x)
        self.f_updated = True
        self.v = np.zeros(self.m, dtype=float)
        self.H = sps.csr_array((self.n, self.n))

    def _update_x(self, x):
        if not np.array_equal(x, self.x):
            _x = xpx.atleast_nd(self.xp.asarray(x), ndim=1, xp=self.xp)
            self.x = self.xp.astype(_x, self.x_dtype)
            self.f_updated = False

    def fun(self, x):
        self._update_x(x)
        if not self.f_updated:
            self.f = self.J.dot(x)
            self.f_updated = True
        return self.f

    def jac(self, x):
        self._update_x(x)
        return self.J

    def hess(self, x, v):
        self._update_x(x)
        self.v = v
        return self.H


class IdentityVectorFunction(LinearVectorFunction):

    def __init__(self, x0, sparse_jacobian):
        n = len(x0)
        if sparse_jacobian or sparse_jacobian is None:
            A = sps.eye_array(n, format='csr')
            sparse_jacobian = True
        else:
            A = np.eye(n)
            sparse_jacobian = False
        super().__init__(A, x0, sparse_jacobian)
