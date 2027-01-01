# Copied from SciPy 1.18.1 by oracle/gen_tables_scipy_sources.py. Do not edit.
# Copyright (c) 2001-2002 Enthought, Inc. 2003, SciPy Developers; the licence
# is in crates/rsympy-scipy/LICENSE-SCIPY.
# From: optimize/_hessian_update_strategy
import numpy as np
from numpy.linalg import norm
from warnings import warn
from scipy._copied.shared import get_blas_funcs, issymmetric


class HessianUpdateStrategy:

    def initialize(self, n, approx_type):
        raise NotImplementedError('The method ``initialize(n, approx_type)`` is not implemented.')

    def update(self, delta_x, delta_grad):
        raise NotImplementedError('The method ``update(delta_x, delta_grad)`` is not implemented.')

    def dot(self, p):
        raise NotImplementedError('The method ``dot(p)`` is not implemented.')

    def get_matrix(self):
        raise NotImplementedError('The method ``get_matrix(p)`` is not implemented.')

    def __matmul__(self, p):
        return self.dot(p)


class FullHessianUpdateStrategy(HessianUpdateStrategy):
    _syr = get_blas_funcs('syr', dtype='d')
    _syr2 = get_blas_funcs('syr2', dtype='d')
    _symv = get_blas_funcs('symv', dtype='d')

    def __init__(self, init_scale='auto'):
        self.init_scale = init_scale
        self.first_iteration = None
        self.approx_type = None
        self.B = None
        self.H = None

    def initialize(self, n, approx_type):
        self.first_iteration = True
        self.n = n
        self.approx_type = approx_type
        if approx_type not in ('hess', 'inv_hess'):
            raise ValueError("`approx_type` must be 'hess' or 'inv_hess'.")
        if self.approx_type == 'hess':
            self.B = np.eye(n, dtype=float)
        else:
            self.H = np.eye(n, dtype=float)

    def _auto_scale(self, delta_x, delta_grad):
        s_norm2 = np.dot(delta_x, delta_x)
        y_norm2 = np.dot(delta_grad, delta_grad)
        ys = np.abs(np.dot(delta_grad, delta_x))
        if ys == 0.0 or y_norm2 == 0 or s_norm2 == 0:
            return 1
        if self.approx_type == 'hess':
            return y_norm2 / ys
        else:
            return ys / y_norm2

    def _update_implementation(self, delta_x, delta_grad):
        raise NotImplementedError('The method ``_update_implementation`` is not implemented.')

    def update(self, delta_x, delta_grad):
        if np.all(delta_x == 0.0):
            return
        if np.all(delta_grad == 0.0):
            warn('delta_grad == 0.0. Check if the approximated function is linear. If the function is linear better results can be obtained by defining the Hessian as zero instead of using quasi-Newton approximations.', UserWarning, stacklevel=2)
            return
        if self.first_iteration:
            if isinstance(self.init_scale, str) and self.init_scale == 'auto':
                scale = self._auto_scale(delta_x, delta_grad)
            else:
                scale = self.init_scale
            replace = False
            if np.size(scale) == 1:
                scale = float(scale)
            elif np.iscomplexobj(scale):
                raise TypeError('init_scale contains complex elements, must be real.')
            else:
                replace = True
                if self.approx_type == 'hess':
                    shape = np.shape(self.B)
                    dtype = self.B.dtype
                else:
                    shape = np.shape(self.H)
                    dtype = self.H.dtype
                scale = np.array(scale, dtype=dtype, copy=True)
                if shape != (init_shape := np.shape(scale)):
                    raise ValueError(f'If init_scale is an array, it must have the dimensions of the hess/inv_hess: {shape}. Got {init_shape}.')
                if not issymmetric(scale):
                    raise ValueError('If init_scale is an array, it must be symmetric (passing scipy.linalg.issymmetric) to be an approximation of a hess/inv_hess.')
            if self.approx_type == 'hess':
                if replace:
                    self.B = scale
                else:
                    self.B *= scale
            elif replace:
                self.H = scale
            else:
                self.H *= scale
            self.first_iteration = False
        self._update_implementation(delta_x, delta_grad)

    def dot(self, p):
        if self.approx_type == 'hess':
            return self._symv(1, self.B, p)
        else:
            return self._symv(1, self.H, p)

    def get_matrix(self):
        if self.approx_type == 'hess':
            M = np.copy(self.B)
        else:
            M = np.copy(self.H)
        li = np.tril_indices_from(M, k=-1)
        M[li] = M.T[li]
        return M


class BFGS(FullHessianUpdateStrategy):

    def __init__(self, exception_strategy='skip_update', min_curvature=None, init_scale='auto'):
        if exception_strategy == 'skip_update':
            if min_curvature is not None:
                self.min_curvature = min_curvature
            else:
                self.min_curvature = 1e-08
        elif exception_strategy == 'damp_update':
            if min_curvature is not None:
                self.min_curvature = min_curvature
            else:
                self.min_curvature = 0.2
        else:
            raise ValueError("`exception_strategy` must be 'skip_update' or 'damp_update'.")
        super().__init__(init_scale)
        self.exception_strategy = exception_strategy

    def _update_inverse_hessian(self, ys, Hy, yHy, s):
        self.H = self._syr2(-1.0 / ys, s, Hy, a=self.H)
        self.H = self._syr((ys + yHy) / ys ** 2, s, a=self.H)

    def _update_hessian(self, ys, Bs, sBs, y):
        self.B = self._syr(1.0 / ys, y, a=self.B)
        self.B = self._syr(-1.0 / sBs, Bs, a=self.B)

    def _update_implementation(self, delta_x, delta_grad):
        if self.approx_type == 'hess':
            w = delta_x
            z = delta_grad
        else:
            w = delta_grad
            z = delta_x
        wz = np.dot(w, z)
        Mw = self @ w
        wMw = Mw.dot(w)
        if wMw <= 0.0:
            scale = self._auto_scale(delta_x, delta_grad)
            if self.approx_type == 'hess':
                self.B = scale * np.eye(self.n, dtype=float)
            else:
                self.H = scale * np.eye(self.n, dtype=float)
            Mw = self @ w
            wMw = Mw.dot(w)
        if wz <= self.min_curvature * wMw:
            if self.exception_strategy == 'skip_update':
                return
            elif self.exception_strategy == 'damp_update':
                update_factor = (1 - self.min_curvature) / (1 - wz / wMw)
                z = update_factor * z + (1 - update_factor) * Mw
                wz = np.dot(w, z)
        if self.approx_type == 'hess':
            self._update_hessian(wz, Mw, wMw, z)
        else:
            self._update_inverse_hessian(wz, Mw, wMw, z)


class SR1(FullHessianUpdateStrategy):

    def __init__(self, min_denominator=1e-08, init_scale='auto'):
        self.min_denominator = min_denominator
        super().__init__(init_scale)

    def _update_implementation(self, delta_x, delta_grad):
        if self.approx_type == 'hess':
            w = delta_x
            z = delta_grad
        else:
            w = delta_grad
            z = delta_x
        Mw = self @ w
        z_minus_Mw = z - Mw
        denominator = np.dot(w, z_minus_Mw)
        if np.abs(denominator) <= self.min_denominator * norm(w) * norm(z_minus_Mw):
            return
        if self.approx_type == 'hess':
            self.B = self._syr(1 / denominator, z_minus_Mw, a=self.B)
        else:
            self.H = self._syr(1 / denominator, z_minus_Mw, a=self.H)
