# `scipy.stats`: the random numbers of the distributions that SymPy samples
# from (_distn_infrastructure.py, _continuous_distns.py, _discrete_distns.py,
# _multivariate.py).

def _state(seed):
    # check_random_state
    import numpy as np
    if seed is None:
        return np.random
    if isinstance(seed, int):
        return np.random.RandomState(seed)
    return seed

# What a distribution has in SciPy.
_METHODS = ('cdf', 'entropy', 'expect', 'fit', 'fit_loc_scale', 'freeze', 'interval', 'isf', 'logcdf', 'logpdf',
            'logpmf', 'logsf', 'mean', 'median', 'moment', 'nnlf', 'pdf', 'pmf', 'ppf', 'sf', 'stats', 'std',
            'support', 'var')

class _rv:
    shapes = ()
    discrete = False

    def _argcheck(self, *args):
        import numpy as np
        return all(np.all(np.asarray(a) > 0) for a in args)

    def _rvs(self, *args, size=None, random_state=None):
        # Use basic inverse cdf algorithm for RV generation as default.
        U = random_state.uniform(size=size)
        return self._ppf(U, *args)

    def _parse(self, args, kwds):
        given = list(args)
        names = list(self.shapes) + ['loc'] + ([] if self.discrete else ['scale']) + ['size']
        if len(given) > len(names):
            raise TypeError(f'_parse_args_rvs() takes from {len(self.shapes) + 1} to {len(names) + 1}'
                            f' positional arguments but {len(given) + 1} were given')
        values = dict(zip(names, given))
        for k, v in kwds.items():
            if k not in names:
                raise TypeError(f"_parse_args_rvs() got an unexpected keyword argument '{k}'")
            if k in values:
                raise TypeError(f"_parse_args_rvs() got multiple values for argument '{k}'")
            values[k] = v
        missing = [n for n in self.shapes if n not in values]
        if missing:
            raise TypeError('_parse_args_rvs() missing %d required positional argument%s: %s' % (
                len(missing), 's' if len(missing) > 1 else '', ' and '.join(repr(n) for n in missing)))
        return ([values[n] for n in self.shapes], values.get('loc', 0), values.get('scale', 1),
                values.get('size'))

    def __getattr__(self, name):
        if name.startswith('_') or name not in _METHODS:
            raise AttributeError(f"'{self.name}_gen' object has no attribute '{name}'")
        from scipy.stats import _not_ported
        _not_ported(f'scipy.stats.{self.name}.{name}')

    def rvs(self, *args, **kwds):
        import numpy as np
        random_state = kwds.pop('random_state', None)
        args, loc, scale, size = self._parse(args, kwds)
        if any(np.ndim(a) for a in list(args) + [loc, scale]):
            from scipy.stats import _not_ported
            _not_ported('rvs with arrays of parameters')
        size = () if size is None else tuple(int(n) for n in np.atleast_1d(size))
        if not (self._argcheck(*args) and scale >= 0):
            raise ValueError("Domain error in arguments. The `scale` parameter must "
                             "be positive for all distributions, and many "
                             "distributions have restrictions on shape parameters. "
                             f"Please see the `scipy.stats.{self.name}` "
                             "documentation for details.")
        if scale == 0:
            return loc*np.ones(size, 'd')
        vals = self._rvs(*args, size=size, random_state=_state(random_state))
        vals = vals*scale + loc
        # Cast to int if discrete
        if self.discrete and not isinstance(self, _rv_sample):
            vals = int(vals) if size == () else vals.astype(np.int64)
        return vals

    def __call__(self, *args, **kwds):
        from scipy.stats import _not_ported
        _not_ported('frozen distributions')

class rv_continuous(_rv):
    def __init__(self, momtype=1, a=None, b=None, xtol=1e-14, badvalue=None, name=None, longname=None, shapes=None, seed=None):
        self.a = -float('inf') if a is None else a
        self.b = float('inf') if b is None else b
        self.xtol = xtol
        self.name = 'Distribution' if name is None else name

    def cdf(self, x):
        from scipy.integrate import quad
        if x <= self.a:
            return 0.0
        if x >= self.b:
            return 1.0
        return quad(self._pdf, self.a, x)[0]

    def _ppf_single(self, q):
        import math
        from scipy.optimize import brentq
        factor = 10.
        left, right = self.a, self.b
        if math.isinf(left):
            left = min(-factor, right)
            while self.cdf(left) - q > 0.:
                left, right = left * factor, left
            # left is now such that cdf(left) <= q
            # if right has changed, then cdf(right) > q
        if math.isinf(right):
            right = max(factor, left)
            while self.cdf(right) - q < 0.:
                left, right = right, right * factor
            # right is now such that cdf(right) >= q
        return brentq(lambda x, q: self.cdf(x) - q, left, right, args=(q,), xtol=self.xtol)

    def _ppf(self, q):
        import numpy as np
        return np.vectorize(self._ppf_single, otypes='d')(q)

class rv_discrete(_rv):
    discrete = True

    def __new__(cls, a=0, b=float('inf'), name=None, badvalue=None, moment_tol=1e-8, values=None, inc=1, longname=None, shapes=None, seed=None):
        if values is not None:
            return object.__new__(_rv_sample)
        return object.__new__(cls)

    def __init__(self, a=0, b=float('inf'), name=None, badvalue=None, moment_tol=1e-8, values=None, inc=1, longname=None, shapes=None, seed=None):
        self.a, self.b, self.name = a, b, name

    def _cdf_single(self, k):
        import numpy as np
        m = np.arange(int(self.a), k + 1)
        return np.sum(self._pmf(m), axis=0)

    def _ppf_single(self, q):
        # Use basic bisection algorithm (_drv2_ppfsingle)
        import math
        b, a = self.b, self.a
        step = 10
        if math.isinf(b):  # Be sure ending point is > q
            b = float(max(100*q, 10))
            while 1:
                if b >= self.b:
                    qb = 1.0
                    break
                qb = self._cdf_single(float(math.floor(b)))
                if qb < q:
                    b += step
                    step *= 2
                else:
                    break
        else:
            qb = 1.0
        step = 10
        if math.isinf(a):  # be sure starting point < q
            a = float(min(-100*q, -10))
            while 1:
                if a <= self.a:
                    qb = 0.0
                    break
                qa = self._cdf_single(float(math.floor(a)))
                if qa > q:
                    a -= step
                    step *= 2
                else:
                    break
        else:
            qa = self._cdf_single(float(math.floor(a)))
        if math.isinf(a) or math.isinf(b):
            raise RuntimeError('Arguments that bracket the requested quantile could not be found.')
        for i in range(2046):
            if qa == q:
                return a
            if qb == q:
                return b
            if b <= a + 1:
                return a if qa > q else b
            c = int((a + b)/2.0)
            qc = self._cdf_single(float(c))
            if qc < q:
                if a == c:
                    raise RuntimeError('updating stopped, endless loop')
                a, qa = c, qc
            elif qc > q:
                if b == c:
                    raise RuntimeError('updating stopped, endless loop')
                b, qb = c, qc
            else:
                return c

    def _ppf(self, q):
        import numpy as np
        return np.vectorize(self._ppf_single, otypes='d')(q)

class _rv_sample(rv_discrete):
    def __init__(self, a=0, b=float('inf'), name=None, badvalue=None, moment_tol=1e-8, values=None, inc=1, longname=None, shapes=None, seed=None):
        import numpy as np
        self.name = name
        xk, pk = values
        if np.shape(xk) != np.shape(pk):
            raise ValueError('xk and pk must have the same shape.')
        if np.less(pk, 0.0).any():
            raise ValueError('All elements of pk must be non-negative.')
        if not np.allclose(np.sum(pk), 1):
            raise ValueError('The sum of provided pk is not 1.')
        if not len(set(np.ravel(xk))) == np.size(xk):
            raise ValueError('xk may not contain duplicate values.')
        indx = np.argsort(np.ravel(xk))
        self.xk = np.take(np.ravel(xk), indx, 0)
        self.pk = np.take(np.ravel(pk), indx, 0)
        self.a, self.b = self.xk[0], self.xk[-1]
        self.qvals = np.cumsum(self.pk, axis=0)

    def _ppf(self, q):
        import numpy as np
        qq, sqq = np.broadcast_arrays(np.asarray(q)[..., None], self.qvals)
        return self.xk[np.argmax(sqq >= qq, axis=-1)]

class _simple(_rv):
    def __init__(self, name, shapes, rvs, discrete=False, check=None):
        self.name, self.shapes, self.discrete = name, tuple(shapes.split()), discrete
        self._draw, self._check = rvs, check

    def _rvs(self, *args, size=None, random_state=None):
        return self._draw(random_state, size, *args)

    def _argcheck(self, *args):
        if self._check is None:
            return all(a > 0 for a in args)
        return self._check(*args)

def _pareto(state, size, b):
    return pow(1 - state.uniform(size=size), -1.0/b)

def _cauchy(state, size):
    # (boost::math::quantile)
    import numpy as np
    def one(p):
        if p == 0 or p == 1:
            return float('inf') if p else -float('inf')
        if p > 0.5:
            p = p - 1
        return 0.0 if p == 0.5 else -1/np.tan(np.pi*p)
    return np.vectorize(one, otypes='d')(state.uniform(size=size))

def _lognorm(state, size, s):
    import numpy as np
    return np.exp(s*state.standard_normal(size))

def _geom(state, size, p):
    import numpy as np
    res = np.asarray(state.geometric(p, size=size))
    return np.where(res < 0, np.iinfo(res.dtype).max, res)

def _yulesimon(state, size, alpha):
    import numpy as np
    E1 = state.standard_exponential(size)
    E2 = state.standard_exponential(size)
    return np.ceil(-E1/np.log1p(-np.exp(-E2/alpha)))

norm = _simple('norm', '', lambda state, size: state.standard_normal(size))
expon = _simple('expon', '', lambda state, size: state.standard_exponential(size))
uniform = _simple('uniform', '', lambda state, size: state.uniform(0.0, 1.0, size))
cauchy = _simple('cauchy', '', _cauchy)
chi2 = _simple('chi2', 'df', lambda state, size, df: state.chisquare(df, size))
gamma = _simple('gamma', 'a', lambda state, size, a: state.standard_gamma(a, size))
lognorm = _simple('lognorm', 's', _lognorm)
pareto = _simple('pareto', 'b', _pareto)
t = _simple('t', 'df', lambda state, size, df: state.standard_t(df, size=size))
beta = _simple('beta', 'a b', lambda state, size, a, b: state.beta(a, b, size))

geom = _simple('geom', 'p', _geom, True, lambda p: 0 < p <= 1)
logser = _simple('logser', 'p', lambda state, size, p: state.logseries(p, size=size), True, lambda p: 0 < p < 1)
nbinom = _simple('nbinom', 'n p', lambda state, size, n, p: state.negative_binomial(n, p, size), True,
                 lambda n, p: n > 0 and 0 < p <= 1)
poisson = _simple('poisson', 'mu', lambda state, size, mu: state.poisson(mu, size), True, lambda mu: mu >= 0)
skellam = _simple('skellam', 'mu1 mu2', lambda state, size, mu1, mu2: state.poisson(mu1, size) - state.poisson(mu2, size), True)
yulesimon = _simple('yulesimon', 'alpha', _yulesimon, True)
zipf = _simple('zipf', 'a', lambda state, size, a: state.zipf(a, size=size), True, lambda a: a > 1)

def _squeeze(out):
    out = out.squeeze()
    return out[()] if out.ndim == 0 else out

def _covariance(cov, dim, name):
    # A number or a list stands for a diagonal matrix.
    import numpy as np
    cov = np.asarray(cov, dtype=float)
    if cov.ndim == 0:
        return cov*np.identity(dim)
    return np.diag(cov) if cov.ndim == 1 else cov

class _multivariate_normal:
    def rvs(self, mean=None, cov=1, size=1, random_state=None):
        import numpy as np
        if mean is not None:
            mean = np.asarray(mean, dtype=float).reshape((-1,))
            dim = mean.shape[0]
        else:
            dim = 1 if np.ndim(cov) == 0 else len(cov)
            mean = np.zeros(dim)
        cov = _covariance(cov, dim, 'cov')
        if cov.shape != (dim, dim):
            raise ValueError(f"Dimension mismatch: array 'cov' is of shape {cov.shape}, but 'mean'"
                             f" is a vector of length {dim}.")
        return _squeeze(_state(random_state).multivariate_normal(mean, cov, size))

class _dirichlet:
    def rvs(self, alpha, size=1, random_state=None):
        import numpy as np
        alpha = np.asarray(alpha)
        if np.min(alpha) <= 0:
            raise ValueError('All parameters must be greater than 0')
        elif alpha.ndim != 1:
            raise ValueError("Parameter vector 'a' must be one dimensional, "
                             f"but a.shape = {alpha.shape}.")
        return _state(random_state).dirichlet(alpha, size=size)

class _multinomial:
    def rvs(self, n, p, size=None, random_state=None):
        import numpy as np
        p = np.array(p, dtype=np.float64, copy=True)
        if abs(1 - p.sum()) > np.finfo(np.float64).eps*10 or np.any(p < 0) or np.any(p > 1) or n < 0:
            raise ValueError("`multinomial.rvs` requires `n > 0`, `(p > 0).all()`, and"
                             "`p.sum() == 1`.")
        return _state(random_state).multinomial(n, p, size)

class _matrix_normal:
    def rvs(self, mean=None, rowcov=1, colcov=1, size=1, random_state=None):
        import numpy as np
        size = int(size)
        if mean is None:
            mean = np.zeros((1 if np.ndim(rowcov) == 0 else len(rowcov), 1 if np.ndim(colcov) == 0 else len(colcov)))
        mean = np.asarray(mean, dtype=float)
        if mean.ndim != 2:
            raise ValueError('Array `mean` must be two dimensional.')
        rows, cols = mean.shape
        rowcov, colcov = _covariance(rowcov, rows, 'rowcov'), _covariance(colcov, cols, 'colcov')
        if rowcov.shape != (rows, rows):
            raise ValueError('Arrays `mean` and `rowcov` must have the same number of rows.')
        if colcov.shape != (cols, cols):
            raise ValueError('Arrays `mean` and `colcov` must have the same number of columns.')
        rowchol, colchol = np.linalg.cholesky(rowcov), np.linalg.cholesky(colcov)
        std_norm = _state(random_state).standard_normal(size=(cols, size, rows)).transpose(1, 2, 0)
        out = np.array([mean + np.dot(np.dot(rowchol, m), colchol.T) for m in std_norm])
        return out.reshape(mean.shape) if size == 1 else out.reshape((size, rows, cols))

class _wishart:
    def rvs(self, df, scale, size=1, random_state=None):
        import numpy as np
        scale = np.asarray(scale, dtype=float)
        if scale.ndim == 0:
            scale = scale.reshape((1, 1))
        elif scale.ndim == 1:
            scale = np.diag(scale)
        dim = scale.shape[0]
        if df is None:
            df = dim
        elif df <= dim - 1:
            raise ValueError('Degrees of freedom must be greater than the '
                             'dimension of scale matrix minus 1.')
        shape = tuple(int(n) for n in np.atleast_1d(size))
        n = 1
        for k in shape:
            n = n*k
        C = np.linalg.cholesky(scale)
        state = _state(random_state)
        n_tril = dim*(dim - 1)//2
        covariances = state.normal(size=n*n_tril).reshape(shape + (n_tril,))
        # Random chi-square variates for diagonal elements
        variances = np.array([state.chisquare(df - (i + 1) + 1, size=n)**0.5 for i in range(dim)])
        variances = variances.reshape((dim,) + shape[::-1]).T
        # Create the A matri(ces) - lower triangular
        A = np.zeros(shape + (dim, dim))
        places = [(i, j) for i in range(dim) for j in range(i)]
        for index in np.ndindex(shape):
            one = np.zeros((dim, dim))
            for k, (i, j) in enumerate(places):
                one[i, j] = covariances[index][k]
            for i in range(dim):
                one[i, i] = variances[index][i]
            CA = np.dot(C, one)
            A[index] = np.dot(CA, CA.T)
        return _squeeze(A)

multivariate_normal = _multivariate_normal()
dirichlet = _dirichlet()
multinomial = _multinomial()
matrix_normal = _matrix_normal()
wishart = _wishart()
