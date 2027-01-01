# What the copied solvers call in other modules of SciPy: written for rsympy,
# on top of the functions of `scipy._native`, which are Rust (`native.rs`).
import inspect
import warnings
import numpy as np
from numpy.linalg import LinAlgError
from scipy import _native
from scipy.integrate import quad
from scipy.sparse import issparse

HAS_ILP64 = False


def _missing(what):
    def not_there(*args, **kwargs):
        _native.not_ported(what)
    return not_there


# ---- scipy._lib._array_api, array_api_extra: numpy is the only library

def array_namespace(*arrays):
    return np


def xp_copy(x, *, dtype=None, copy=True, xp=None):
    return np.array(x, dtype=dtype)


def xp_promote(*args, force_floating=False, xp=None):
    dtype = xp_result_type(*args, force_floating=force_floating)
    args = [None if a is None else np.asarray(a).astype(dtype) for a in args]
    return args[0] if len(args) == 1 else args


def xp_result_type(*args, force_floating=False, xp=None):
    args = [np.asarray(a) if np.iterable(a) else a for a in args if a is not None]
    if force_floating:
        args.append(1.0)
    return np.result_type(*args)


def xp_size(x):
    return np.size(x)


def xp_swapaxes(a, axis1, axis2, xp=None):
    return np.swapaxes(a, axis1, axis2)


def _asarray(a, dtype=None, order=None, copy=None, xp=None, check_finite=False, subok=False):
    return np.asarray(a, dtype=dtype)


def _ensure_float_array(arr, xp=None):
    if type(arr) in {list, tuple, float, int}:
        arr = np.asarray(arr)
    return arr.astype(np.float64) if np.issubdtype(arr.dtype, np.integer) else arr


class _At:
    def __init__(self, x, place=None):
        self.x = x
        self.place = place

    def __getitem__(self, place):
        return _At(self.x, place)

    def set(self, value):
        x = np.array(self.x)
        x[self.place] = value
        return x


class xpx:
    @staticmethod
    def atleast_nd(x, *, ndim, xp=None):
        x = np.asarray(x)
        while x.ndim < ndim:
            x = np.expand_dims(x, 0)
        return x

    @staticmethod
    def at(x):
        return _At(x)

    @staticmethod
    def create_diagonal(x, *, offset=0, xp=None):
        return np.diag(x, k=offset)

    @staticmethod
    def apply_where(cond, args, f1, f2=None, *, fill_value=None, xp=None):
        cond, *args = np.broadcast_arrays(cond, *(args if isinstance(args, tuple) else (args,)))
        there = f1(*(a[cond] for a in args))
        out = np.full(cond.shape, 0.0, dtype=np.asarray(there).dtype)
        if f2 is not None:
            out[~cond] = f2(*(a[~cond] for a in args))
        else:
            fill_value = np.broadcast_to(fill_value, cond.shape)
            out[~cond] = fill_value[~cond]
        out[cond] = there
        return out


# ---- scipy._lib._util

class _ScalarFunctionWrapper:
    def __init__(self, f, args=None):
        self.f = f
        self.args = [] if args is None else args
        self.nfev = 0

    def __call__(self, x):
        fx = self.f(np.copy(x), *self.args)
        self.nfev += 1
        if not np.isscalar(fx):
            _dt = getattr(fx, 'dtype', np.dtype(np.float64))
            try:
                fx = _dt.type(np.asarray(fx).item())
            except (TypeError, ValueError) as e:
                raise ValueError('The user-provided objective function must return a scalar value.') from e
        return fx


class MapWrapper:
    def __init__(self, pool=1):
        self.pool = None
        self._mapfunc = map
        if callable(pool):
            self.pool = pool
            self._mapfunc = self.pool
        elif int(pool) != 1:
            _native.not_ported('more than one worker')

    def __enter__(self):
        return self

    def __exit__(self, exc_type, exc_value, traceback):
        pass

    def __call__(self, func, iterable):
        return self._mapfunc(func, iterable)


def _workers_wrapper(func):
    def inner(*args, **kwds):
        kwargs = kwds.copy()
        if kwargs.get('workers') is None:
            kwargs['workers'] = map
        with MapWrapper(kwargs['workers']) as mf:
            kwargs['workers'] = mf
            return func(*args, **kwargs)
    inner.__name__ = func.__name__
    return inner


def wrapped_inspect_signature(callable):
    return inspect.signature(callable)


class _FullArgSpec:
    def __init__(self, args, varargs):
        self.args = args
        self.varargs = varargs


def _getfullargspec(func):
    args = _native.arguments(func)
    if args is not None:
        return _FullArgSpec(args, None)
    ps = inspect.signature(func).parameters.values()
    P = inspect.Parameter
    varargs = [p.name for p in ps if p.kind == P.VAR_POSITIONAL]
    return _FullArgSpec([p.name for p in ps if p.kind in [P.POSITIONAL_OR_KEYWORD, P.POSITIONAL_ONLY]],
                        varargs[0] if varargs else None)


def check_random_state(seed):
    if seed is None or seed is np.random:
        return np.random
    if isinstance(seed, (int, np.integer)):
        return np.random.RandomState(seed)
    return seed


def _asarray_validated(a, check_finite=True, sparse_ok=False, objects_ok=False, mask_ok=False, as_inexact=False):
    if issparse(a):
        raise ValueError('Sparse arrays/matrices are not supported by this function. '
                         'Perhaps one of the `scipy.sparse.linalg` functions '
                         'would work instead.')
    toarray = np.asarray_chkfinite if check_finite else np.asarray
    a = toarray(a)
    if a.dtype == np.dtype('O'):
        raise ValueError('object arrays are not supported')
    if as_inexact and not np.issubdtype(a.dtype, np.inexact):
        a = toarray(a, dtype=np.float64)
    return a


def _contains_nan(a, nan_policy='propagate', *, xp_omit_okay=False, xp=None):
    if nan_policy not in ('propagate', 'raise', 'omit'):
        policies = {'propagate', 'raise', 'omit'}
        raise ValueError(f"nan_policy must be one of {policies}.")
    if np.size(a) == 0 or not np.issubdtype(a.dtype, np.inexact):
        return False
    contains_nan = np.any(np.isnan(a))
    if nan_policy == 'raise' and contains_nan:
        raise ValueError("The input contains nan values")
    return contains_nan


# ---- scipy.linalg

def _checked(a, check_finite=True):
    return np.asarray_chkfinite(a) if check_finite else np.asarray(a)


def norm(a, ord=None):
    return np.linalg.norm(a, ord)


lanorm = norm


def svd(a, full_matrices=True, compute_uv=True, overwrite_a=False, check_finite=True, lapack_driver='gesdd'):
    if full_matrices:
        _native.not_ported('svd with full matrices')
    u, s, vt = _native.svd(_checked(a, check_finite))
    return (u, s, vt) if compute_uv else s


def qr(a, overwrite_a=False, lwork=None, mode='full', pivoting=False, check_finite=True):
    if mode != 'economic' or pivoting:
        _native.not_ported('qr of this kind')
    return _native.qr(_checked(a, check_finite))


def cholesky(a, lower=False, overwrite_a=False, check_finite=True):
    a = _checked(a, check_finite)
    # (the upper half is read, or the lower one)
    c, info = _native.cholesky(a if lower else a.T)
    if info > 0:
        raise LinAlgError(f"{info}-th leading minor of the array is not positive definite")
    return c if lower else c.T


def cho_factor(a, lower=False, overwrite_a=False, check_finite=True):
    return cholesky(a, lower=lower, check_finite=check_finite), lower


def solve_triangular(a, b, trans=0, lower=False, unit_diagonal=False, overwrite_b=False, check_finite=True):
    a, b = _checked(a, check_finite), _checked(b, check_finite)
    if a.shape[0] != a.shape[1]:
        raise ValueError('expected square matrix')
    if a.shape[0] != b.shape[0]:
        raise ValueError(f'shapes of a {a.shape} and b {b.shape} are incompatible')
    if unit_diagonal:
        _native.not_ported('solve_triangular with unit_diagonal')
    transposed = trans not in (0, 'N')
    if lower:
        a, transposed = a.T, not transposed
    zero = np.nonzero(np.diag(a) == 0)[0]
    if len(zero):
        raise LinAlgError(f"singular matrix: resolution failed at diagonal {zero[0]}")
    return _native.upper(a, b, transposed)


def cho_solve(c_and_lower, b, overwrite_b=False, check_finite=True):
    c, lower = c_and_lower
    if lower:
        c = c.T
    return _native.upper(c, _native.upper(c, _checked(b, check_finite), True), False)


def get_lapack_funcs(name, arrays=()):
    if name != 'trtri':
        _native.not_ported(name)

    def trtri(r):
        zero = np.nonzero(np.diag(r) == 0)[0]
        if len(zero):
            return r, int(zero[0]) + 1
        return _native.upper(r, np.eye(len(r)), False), 0
    return trtri


def _syr(alpha, x, a):
    return a + np.triu(np.outer(x, alpha*x))


def _syr2(alpha, x, y, a):
    return a + np.triu(np.outer(x, alpha*y) + np.outer(y, alpha*x))


def _symv(alpha, a, x):
    return alpha*((np.triu(a) + np.triu(a, 1).T) @ x)


def get_blas_funcs(name, arrays=(), dtype=None):
    return staticmethod({'syr': _syr, 'syr2': _syr2, 'symv': _symv}[name])


def lu_factor(a, overwrite_a=False, check_finite=True):
    a = _checked(a, check_finite)
    lu, swaps, regular = _native.lu_factor(a)
    if not regular:
        k = int(np.nonzero(np.diag(lu) == 0)[0][0]) + 1
        warnings.warn(f"Diagonal number {k} is exactly zero. Singular matrix.", LinAlgWarning, stacklevel=2)
    return lu, swaps


def lu_solve(lu_and_piv, b, trans=0, overwrite_b=False, check_finite=True):
    lu, swaps = lu_and_piv
    return _native.lu_solve(lu, swaps, _checked(b, check_finite), trans != 0)


class LinAlgWarning(RuntimeWarning):
    pass


def issymmetric(a, atol=None, rtol=None):
    a = np.asarray(a)
    if atol is None and rtol is None:
        return bool(np.all(a == a.T))
    return bool(np.allclose(a, a.T, atol=0.0 if atol is None else atol, rtol=0.0 if rtol is None else rtol))


# ---- scipy.sparse: only full matrices reach the solvers here

def csr_array(a):
    # (the second derivative of a linear function)
    if not isinstance(a, tuple):
        _native.not_ported('a sparse Jacobian matrix')
    return np.zeros(a)


class sps:
    issparse = staticmethod(issparse)
    csr_array = staticmethod(csr_array)
    eye_array = staticmethod(_missing('a sparse matrix here'))


csc_array = csc_matrix = eye_array = find = _missing('a sparse Jacobian matrix')
safely_cast_index_arrays = splu = group_columns = _missing('a sparse Jacobian matrix')
_sparse_difference = _missing('a sparse Jacobian matrix')
_linear_operator_difference = _missing('a Hessian matrix from differences')
lsmr = aslinearoperator = _missing('the method lsmr')


def isspmatrix(x):
    return issparse(x)


class LinearOperator:
    def __new__(cls, *args, **kwargs):
        if cls is LinearOperator:
            _native.not_ported('LinearOperator')
        return object.__new__(cls)

    def __init__(self, dtype, shape):
        self.dtype = np.dtype(dtype)
        self.shape = shape
        self.ndim = 2

    def matvec(self, x):
        x = np.asanyarray(x)
        M, N = self.shape
        if x.shape != (N,) and x.shape != (N, 1):
            raise ValueError('dimension mismatch')
        y = np.asarray(self._matvec(x))
        return y.reshape(M) if x.ndim == 1 else y.reshape(M, 1)

    def matmat(self, X):
        return self._matmat(np.asanyarray(X))

    def dot(self, x):
        if np.isscalar(x):
            _native.not_ported('a multiple of a LinearOperator')
        x = np.asarray(x)
        return self.matvec(x) if x.ndim == 1 or x.ndim == 2 and x.shape[1] == 1 else self.matmat(x)

    def __call__(self, x):
        return self.dot(x)

    def __mul__(self, x):
        return self.dot(x)

    def __matmul__(self, x):
        if np.isscalar(x):
            raise ValueError('Scalar operands are not allowed, use \'*\' instead')
        return self.dot(x)

    def __repr__(self):
        M, N = self.shape
        return f'<{M}x{N} {self.__class__.__name__} with dtype={self.dtype}>'


# ---- the other methods of scipy.optimize

_minimize_cobyla = _missing("minimize with the method 'COBYLA'")
_minimize_cobyqa = _missing("minimize with the method 'COBYQA'")
_minimize_tnc = _missing("minimize with the method 'TNC'")
_minimize_trust_krylov = _missing("minimize with the method 'trust-krylov'")
_minimize_trustregion_constr = _missing("minimize with the method 'trust-constr'")
_minimize_trustregion_exact = _missing("minimize with the method 'trust-exact'")
_root_nonlin_solve = _missing('root with this method')


# ---- MINPACK (_minpackmodule.c)

def _plain(func, args, size=None):
    def call(x, *more):
        r = np.asarray(func(x, *args), dtype=np.float64)
        if size is not None and r.size != size:
            raise ValueError('The array returned by a function changed size between calls')
        return r
    return call


def _start(func, x0, args):
    x = np.array(x0, dtype=np.float64)
    # (it learns the size of the result from one more call)
    return x, np.asarray(func(x, *args), dtype=np.float64).size


class _minpack:
    @staticmethod
    def _hybrd(func, x0, args, full_output, xtol, maxfev, ml, mu, epsfcn, factor, diag):
        x, m = _start(func, x0, args)
        n = len(x)
        band = None if ml < 0 and mu < 0 else (ml if ml >= 0 else n - 1, mu if mu >= 0 else n - 1)
        x, fvec, info, nfev, njev, fjac, r, qtf, order = _native.hybrid(
            _plain(func, args, n), None, x, xtol, maxfev, epsfcn, band, factor, diag)
        return x, {'fvec': fvec, 'nfev': nfev, 'fjac': fjac.reshape(n, n), 'r': r, 'qtf': qtf}, info

    @staticmethod
    def _hybrj(func, Dfun, x0, args, full_output, col_deriv, xtol, maxfev, factor, diag):
        x, m = _start(func, x0, args)
        n = len(x)
        x, fvec, info, nfev, njev, fjac, r, qtf, order = _native.hybrid(
            _plain(func, args, n), _minpack._matrix(Dfun, args, n, n, col_deriv), x, xtol, maxfev, 0.0, None,
            factor, diag)
        return x, {'fvec': fvec, 'nfev': nfev, 'njev': njev, 'fjac': fjac.reshape(n, n), 'r': r, 'qtf': qtf}, info

    @staticmethod
    def _matrix(Dfun, args, m, n, col_deriv):
        plain = _plain(Dfun, args, m * n)
        # (the solvers want the matrix by columns)
        return plain if col_deriv else lambda x: plain(x).reshape(m, n).T

    @staticmethod
    def _least_squares(func, Dfun, x0, args, full_output, ftol, xtol, gtol, maxfev, epsfcn, factor, diag, col_deriv=0):
        x, m = _start(func, x0, args)
        n = len(x)
        x, fvec, info, nfev, njev, fjac, r, qtf, order = _native.least_squares(
            _plain(func, args, m), Dfun and _minpack._matrix(Dfun, args, m, n, col_deriv), x, m, ftol, xtol, gtol,
            maxfev, epsfcn, factor, diag)
        if not full_output:
            return x, info
        out = {'fvec': fvec, 'nfev': nfev, 'njev': njev, 'fjac': fjac.reshape(n, m), 'ipvt': order, 'qtf': qtf}
        if Dfun is None:
            del out['njev']
        return x, out, info

    @staticmethod
    def _lmdif(func, x0, args, full_output, ftol, xtol, gtol, maxfev, epsfcn, factor, diag):
        return _minpack._least_squares(func, None, x0, args, full_output, ftol, xtol, gtol, maxfev, epsfcn, factor,
                                       diag)

    @staticmethod
    def _lmder(func, Dfun, x0, args, full_output, col_deriv, ftol, xtol, gtol, maxfev, factor, diag):
        return _minpack._least_squares(func, Dfun, x0, args, full_output, ftol, xtol, gtol, maxfev, 0.0, factor,
                                       diag, col_deriv)


# ---- _zerosmodule.c

class _zeros:
    @staticmethod
    def _find(method, f, a, b, xtol, rtol, maxiter, args, full_output, disp):
        if xtol < 0:
            raise ValueError('xtol must be >= 0')
        if maxiter < 0:
            raise ValueError('maxiter must be >= 0')
        x, calls, iterations, converged = _native.root(
            method, (lambda x: f(x, *args)) if args else f, float(a), float(b), float(xtol), float(rtol), maxiter)
        if not converged and disp:
            raise RuntimeError(f'Failed to converge after {iterations} iterations.')
        return (x, calls, iterations, 0 if converged else -2) if full_output else x

    @staticmethod
    def _bisect(*args):
        return _zeros._find('bisect', *args)

    @staticmethod
    def _ridder(*args):
        return _zeros._find('ridder', *args)

    @staticmethod
    def _brentq(*args):
        return _zeros._find('brentq', *args)

    @staticmethod
    def _brenth(*args):
        return _zeros._find('brenth', *args)


# ---- _lbfgsbmodule.c

class _lbfgsb:
    def __init__(self):
        self.native = None

    def setulb(self, m, x, l, u, nbd, f, g, factr, pgtol, wa, iwa, task, lsave, isave, dsave, maxls, ln_task):
        if task[0] == 5:
            return
        if self.native is None:
            if m <= 0 or factr < 0:
                task[0], task[1] = 7, 711 if m <= 0 else 702
                return
            low = np.where((nbd == 1) | (nbd == 2), l, -np.inf)
            high = np.where(nbd >= 2, u, np.inf)
            self.native = _native.Lbfgsb(low, high, m, float(factr), float(pgtol), maxls)
        task[0], task[1] = self.native.advance(x, float(f), g)
        if task[0] != 3:
            n = len(x)
            wa[0:m * n], wa[m * n:2 * m * n], isave[30] = self.native.memory()


# ---- _slsqpmodule.c

def slsqp(state_dict, fx, g, C, d, x, mult, xl, xu, buffer, indices):
    m = state_dict['m']
    if '_native' not in state_dict:
        state_dict['_native'] = _native.Slsqp(state_dict['n'], m, state_dict['meq'], float(state_dict['acc']),
                                              state_dict['itermax'])
    state_dict['mode'], state_dict['iter'] = state_dict['_native'].advance(x, float(fx), g, C, d, mult, xl, xu)


# ---- _odepackmodule.c

class _odepack:
    @staticmethod
    def function(fcn, args, n, tfirst):
        def call(t, y):
            r = np.asarray(fcn(t, y, *args) if tfirst else fcn(y, t, *args), dtype=np.float64)
            if r.ndim > 1:
                raise RuntimeError(f"The array returned by func must be one-dimensional, but got ndim={r.ndim}.")
            if r.size != n:
                raise RuntimeError(f"The size of the array returned by func ({r.size}) does not match "
                                   f"the size of y0 ({n}).")
            return r
        return call

    @staticmethod
    def matrix(Dfun, args, n, tfirst, col_deriv, band):
        rows = n if band is None else band[0] + band[1] + 1
        there = (n, rows) if col_deriv else (rows, n)

        def call(t, y):
            r = np.asarray(Dfun(t, y, *args) if tfirst else Dfun(y, t, *args), dtype=np.float64)
            if r.ndim > 2:
                raise RuntimeError(f"The Jacobian array must be two dimensional, but got ndim={r.ndim}.")
            shape = (1,) * (2 - r.ndim) + r.shape
            if shape != there:
                raise RuntimeError(f"Expected a {'' if band is None else 'banded '}Jacobian array with shape "
                                   f"({there[0]}, {there[1]}), but got ({r.shape[0] if r.ndim else 1}, "
                                   f"{r.shape[1] if r.ndim == 2 else r.shape[0] if r.ndim else 1})")
            r = r.reshape(there)
            if not col_deriv:
                r = r.T
            if band is None:
                return r
            # (the solver wants the full matrix by columns)
            ml, mu = band
            full = np.zeros((n, n))
            for j in range(n):
                for i in range(max(0, j - mu), min(n, j + ml + 1)):
                    full[j, i] = r[j, mu + i - j]
            return full
        return call

    @staticmethod
    def tolerance(o, n):
        if o is None:
            return np.array([1.49012e-08])
        o = np.asarray(o, dtype=np.float64)
        if o.ndim and o.shape[0] != n:
            raise _odepack.error("Tolerances must be an array of the same length as the\n     number of equations"
                                 " or a scalar.")
        return np.atleast_1d(o)

    class error(Exception):
        pass

    @staticmethod
    def lengths(n, stiff, band, mxordn, mxords):
        full = n * n if band is None else (2 * band[0] + band[1] + 1) * n
        return max(20 + (mxordn + 1) * n, 20 + (mxords + 1) * n + full + 2) + 3 * n, 20 + n

    @staticmethod
    def odeint(fcn, y0, t, args, Dfun, col_deriv, ml, mu, full_output, rtol, atol, tcrit, h0, hmax, hmin, ixpr,
               mxstep, mxhnil, mxordn, mxords, tfirst):
        band = None if ml < 0 and mu < 0 else (max(ml, 0), max(mu, 0))
        if not isinstance(args, tuple):
            raise _odepack.error("Extra arguments must be in a tuple.")
        if not callable(fcn) or Dfun is not None and not callable(Dfun):
            raise _odepack.error("The function and its Jacobian must be callable functions.")
        y = np.asarray(y0, dtype=np.float64)
        if y.ndim > 1:
            raise ValueError("Initial condition y0 must be one-dimensional.")
        y = np.atleast_1d(y).copy()
        tout = np.asarray(t, dtype=np.float64)
        if tout.ndim > 1:
            raise ValueError("Output times t must be one-dimensional.")
        tout = np.atleast_1d(tout)
        n, ntimes = y.size, tout.size
        rtol, atol = _odepack.tolerance(rtol, n), _odepack.tolerance(atol, n)
        yout = np.empty((ntimes, n))
        k = 0
        while k < ntimes and tout[k] == tout[0]:
            yout[k] = y
            k += 1
        crit = None if tcrit is None else np.atleast_1d(np.asarray(tcrit, dtype=np.float64))
        crit_ind = 0
        floats = {name: np.zeros(max(ntimes - 1, 0)) for name in ('hu', 'tcur', 'tolsf', 'tsw')}
        ints = {name: np.zeros(max(ntimes - 1, 0), dtype=np.int32) for name in ('nst', 'nfe', 'nje', 'nqu', 'mused')}
        istate, imxer, lenrw, leniw = 1, 0, 0, 0
        if k < ntimes:
            f = _odepack.function(fcn, args, n, tfirst)
            jac = Dfun and _odepack.matrix(Dfun, args, n, tfirst, col_deriv, band)
            solver = _native.Lsoda(n, float(tout[0]), rtol, atol, float(h0), float(hmax), float(hmin), mxstep, mxordn,
                                   mxords)
        while k < ntimes and istate > 0:
            stop = None
            if crit is not None and crit_ind < len(crit):
                if tout[k] > crit[crit_ind]:
                    crit_ind += 1
                if crit_ind < len(crit):
                    stop = float(crit[crit_ind])
            istate = solver.advance(f, jac, band, y, float(tout[k]), stop, False)
            if full_output:
                for name, array in list(floats.items()) + list(ints.items()):
                    array[k - 1] = getattr(solver, name)
                imxer = solver.imxer if istate in (-4, -5) else -1
                lenrw, leniw = _odepack.lengths(n, solver.mused == 2, band, mxordn or 12, mxords or 5)
            yout[k] = y
            k += 1
        # (SciPy leaves what the memory held in the rows that it did not reach)
        yout[k:] = np.nan
        for array in floats.values():
            array[max(k - 1, 0):] = np.nan
        if not full_output:
            return yout, istate
        floats.update({name: ints[name] for name in ('nst', 'nfe', 'nje', 'nqu')})
        return yout, floats | {'imxer': imxer, 'lenrw': lenrw, 'leniw': leniw, 'mused': ints['mused']}, istate


class _LsodaIntegrator:
    messages = {
        2: "Integration successful.",
        -1: "Excess work done on this call (perhaps wrong Dfun type).",
        -2: "Excess accuracy requested (tolerances too small).",
        -3: "Illegal input detected (internal error).",
        -4: "Repeated error test failures (internal error).",
        -5: "Repeated convergence failures (perhaps bad Jacobian or tolerances).",
        -6: "Error weight became zero during problem.",
        -7: "Internal workspace insufficient to finish (internal error)."
    }

    def __init__(self, with_jacobian, rtol, atol, max_step, min_step, first_step, lband, uband):
        self.with_jacobian = with_jacobian
        self.settings = (np.atleast_1d(np.asarray(rtol, dtype=np.float64)),
                         np.atleast_1d(np.asarray(atol, dtype=np.float64)),
                         float(first_step), float(max_step), float(min_step), 500, 12, 5)
        self.band = None if lband is None and uband is None else (lband or 0, uband or 0)
        self.call_args = [rtol, atol, 1, 1, None, None, None]
        self.success = 1
        self.solver = None

    def start(self, n, t):
        self.solver = _native.Lsoda(n, float(t), *self.settings)
        self.rwork = np.zeros(20 + 13 * n)
        self.iwork = np.zeros(20, dtype=np.int32)

    def run(self, f, jac, y0, t0, t1, f_params, jac_params):
        solver, n = self.solver, len(y0)
        y = np.array(y0, dtype=np.float64)
        matrix = _odepack.matrix(jac, (), n, True, False, self.band) if self.with_jacobian else None
        istate = solver.advance(_odepack.function(f, (), n, True), matrix, self.band, y, float(t1),
                                float(self.rwork[0]), self.call_args[2] == 5)
        if istate < 0:
            warnings.warn(f"lsoda: {self.messages.get(istate, f'Unexpected istate={istate:d}'):s}", stacklevel=2)
            self.success = 0
        else:
            self.success = 1
        yh = solver.history
        self.rwork[20:20 + len(yh)] = yh
        self.rwork[10], self.rwork[11], self.rwork[12] = solver.hu, solver.h, solver.tcur
        self.iwork[10:15] = [solver.nst, solver.nfe, solver.nje, solver.nqu, solver.nq]
        return y, solver.t


class ode:
    # (only what `scipy.integrate.LSODA` does with it)
    def __init__(self, f, jac=None):
        self.f = f
        self.jac = jac
        self.f_params = self.jac_params = ()

    def set_integrator(self, name, **params):
        self._integrator = _LsodaIntegrator(self.jac is not None, **params)

    def set_initial_value(self, y, t=0.0):
        self._y = np.asarray(y, dtype=np.float64)
        self.t = t
        self._integrator.start(len(self._y), t)

    def successful(self):
        return self._integrator.success == 1
