# `scipy.sparse`: matrices that keep their format's name and an array of all
# their elements. (Those that SymPy makes are small.)

class spmatrix:
    # The format that a product or a sum of matrices of this one has
    _sum = 'csr'
    _transposed = None
    _kind = 'matrix'
    _stored = None

    def __init__(self, arg1, shape=None, dtype=None, copy=False, blocksize=None):
        import numpy as np
        if isinstance(arg1, spmatrix):
            full = arg1._full
            if arg1.format == 'bsr' and self.format != 'bsr':
                # (the zeros of a block stay among the numbers)
                self._stored = arg1.nnz
        elif isinstance(arg1, tuple) and len(arg1) == 2 and not isinstance(arg1[0], (tuple, list, np.ndarray)):
            # (M, N)
            full = np.zeros(arg1, dtype=dtype or 'float64')
        elif isinstance(arg1, tuple) and len(arg1) == 2 and self.format in ('coo', 'csr', 'csc'):
            # (data, (row, col)): elements at the same place are added
            data, (row, col) = arg1
            data = np.asarray(data)
            row, col = [int(i) for i in row], [int(j) for j in col]
            if shape is None:
                if not len(row):
                    raise ValueError('cannot infer dimensions from zero sized index arrays')
                shape = (max(row) + 1, max(col) + 1)
            full = np.zeros(shape, dtype=dtype or data.dtype)
            for x, i, j in zip(data, row, col):
                if i >= shape[0]:
                    raise ValueError(f'axis 0 index {i} exceeds matrix dimension {shape[0]}')
                if j >= shape[1]:
                    raise ValueError(f'axis 1 index {j} exceeds matrix dimension {shape[1]}')
                full[i, j] += x
        elif isinstance(arg1, tuple):
            from scipy.sparse import _not_ported
            _not_ported('a sparse matrix from these arrays')
        else:
            full = np.array(np.asarray(arg1), copy=True)
            if full.ndim < 2:
                full = full.reshape((1, -1))
            if full.ndim > 2:
                raise ValueError(f'invalid input shape {full.shape}: expected 1D or 2D')
        if full.dtype == object:
            raise ValueError(f'scipy.sparse does not support dtype {full.dtype}.')
        if dtype is not None:
            full = full.astype(dtype)
        self._full = full
        if self.format == 'bsr':
            self._block = blocksize or (1, 1)

    @property
    def shape(self):
        return self._full.shape

    @property
    def dtype(self):
        return self._full.dtype

    @property
    def ndim(self):
        return 2

    @property
    def nnz(self):
        # (all numbers of a diagonal or a block that is not zero are stored)
        import numpy as np
        if self.format == 'dia':
            return sum(len(self.diagonal(k)) for k in self._offsets())
        if self.format == 'bsr':
            (m, n), (r, c) = self.shape, self._block
            blocks = [self._full[i:i + r, j:j + c] for i in range(0, m, r) for j in range(0, n, c)]
            return r*c*sum(1 for b in blocks if np.any(b != 0))
        return self.count_nonzero() if self._stored is None else self._stored

    def _offsets(self):
        m, n = self.shape
        return [k for k in range(1 - m, n) if any(self.diagonal(k) != 0)]

    @property
    def T(self):
        return self.transpose()

    def _new(self, full, format=None):
        return _FORMATS[format or self.format](full)

    def __repr__(self):
        m, n = self.shape
        more = ''
        if self.format == 'dia':
            more = f' ({len(self._offsets())} diagonals)'
        elif self.format == 'bsr':
            more = ' (blocksize={}x{})'.format(*self._block)
        return (f"<{_NAMES[self.format]} sparse {self._kind} of dtype '{self.dtype}'\n"
                f"\twith {self.nnz} stored elements{more} and shape ({m}, {n})>")

    def toarray(self, order=None, out=None):
        # (they are added to zeros, so none is -0.0)
        import numpy as np
        return np.zeros(self.shape, dtype=self.dtype) + self._full

    def todense(self, order=None, out=None):
        import numpy as np
        return np.asmatrix(self.toarray())

    def asformat(self, format, copy=False):
        if format in (None, self.format):
            return self
        return _FORMATS[format](self)

    def tocsr(self, copy=False):
        return self.asformat('csr')

    def tocsc(self, copy=False):
        return self.asformat('csc')

    def tocoo(self, copy=False):
        return self.asformat('coo')

    def tolil(self, copy=False):
        return self.asformat('lil')

    def todia(self, copy=False):
        return self.asformat('dia')

    def tobsr(self, blocksize=None, copy=False):
        return self.asformat('bsr')

    def copy(self):
        return self._new(self._full.copy())

    def astype(self, dtype, casting='unsafe', copy=True):
        return self._new(self._full.astype(dtype))

    def transpose(self, axes=None, copy=False):
        if axes is not None and axes != (1, 0):
            raise ValueError("Sparse matrices do not support an 'axes' parameter because swapping"
                             " dimensions is the only logical permutation.")
        return self._new(self._full.T, self._transposed)

    def conjugate(self, copy=True):
        return self._new(self._full.conj())

    def conj(self, copy=True):
        return self.conjugate()

    def getH(self):
        return self.conjugate().transpose()

    def nonzero(self):
        return self._full.nonzero()

    def count_nonzero(self):
        import numpy as np
        return int(np.count_nonzero(self._full))

    def diagonal(self, k=0):
        import numpy as np
        return np.diagonal(self._full, k).copy()

    def trace(self, offset=0):
        return self.diagonal(k=offset).sum()

    def sum(self, axis=None):
        import numpy as np
        total = self._full.sum(axis)
        return total if axis is None else np.asmatrix(total.reshape((1, -1) if axis in (0, -2) else (-1, 1)))

    def __len__(self):
        raise TypeError('sparse array length is ambiguous; use getnnz() or shape[0]')

    def __bool__(self):
        if self.shape == (1, 1):
            return self.count_nonzero() != 0
        raise ValueError('The truth value of an array with more than one element is ambiguous.'
                         ' Use a.any() or a.all().')

    def _with(self, other, f):
        if isinstance(other, spmatrix):
            if other.shape != self.shape:
                raise ValueError('inconsistent shapes')
            return self._new(f(self._full, other._full), self._sum)
        return NotImplemented

    def __add__(self, other):
        import numpy as np
        if np.isscalar(other):
            if other == 0:
                return self.copy()
            raise NotImplementedError('adding a nonzero scalar to a sparse array is not supported')
        if isinstance(other, np.ndarray):
            return np.asmatrix(self._full + other)
        return self._with(other, lambda a, b: a + b)

    def __radd__(self, other):
        return self.__add__(other)

    def __sub__(self, other):
        import numpy as np
        if np.isscalar(other):
            if other == 0:
                return self.copy()
            raise NotImplementedError('subtracting a nonzero scalar from a sparse array is not supported')
        if isinstance(other, np.ndarray):
            return np.asmatrix(self._full - other)
        return self._with(other, lambda a, b: a - b)

    def __rsub__(self, other):
        import numpy as np
        if np.isscalar(other) and other == 0:
            return -self.copy()
        if isinstance(other, np.ndarray):
            return np.asmatrix(other - self._full)
        return NotImplemented

    def __neg__(self):
        return self._new(-self._full, self._sum if self.format == 'lil' else None)

    def _dot(self, other):
        import numpy as np
        if isinstance(other, spmatrix):
            if self.shape[1] != other.shape[0]:
                raise ValueError('matmul: dimension mismatch with signature (n,k=%d),(k=%d,m)->(n,m)'
                                 % (self.shape[1], other.shape[0]))
            kept = {('csc', 'csc'): 'csc', ('bsr', 'bsr'): 'bsr', ('dia', 'dia'): 'dia'}
            return self._new(np.dot(self._full, other._full), kept.get((self.format, other.format), 'csr'))
        out = np.dot(self._full, np.asarray(other))
        return np.asmatrix(out) if isinstance(other, np.matrix) else out

    def __matmul__(self, other):
        import numpy as np
        if np.isscalar(other):
            raise ValueError("Scalar operands are not allowed, use '*' instead")
        return self._dot(other)

    def __mul__(self, other):
        import numpy as np
        if np.isscalar(other):
            return self._new(self._full*other, self._scaled())
        return self._dot(other)

    def _scaled(self):
        return self.format

    def __rmul__(self, other):
        import numpy as np
        if np.isscalar(other):
            return self.__mul__(other)
        out = np.dot(np.asarray(other), self._full)
        return np.asmatrix(out) if isinstance(other, np.matrix) else out

    def __truediv__(self, other):
        import numpy as np
        if np.isscalar(other):
            return self._new(self._full/other, self._scaled())
        from scipy.sparse import _not_ported
        _not_ported('the quotient of sparse matrices')

    def __pow__(self, power):
        m, n = self.shape
        if m != n:
            raise TypeError('sparse matrix is not square')
        if power != int(power):
            raise ValueError('exponent must be an integer')
        power = int(power)
        if power < 0:
            raise ValueError('exponent must be >= 0')
        if power == 0:
            out = eye(m, dtype=self.dtype)
            out._kind = 'array'
            return out
        out = self.copy()
        for i in range(power - 1):
            out = out @ self
        return out

    def __eq__(self, other):
        import numpy as np
        if isinstance(other, spmatrix):
            if self.shape != other.shape:
                return False
            return csr_matrix(self._full == other._full)
        if np.isscalar(other):
            return csr_matrix(self._full == other)
        return NotImplemented

    def __ne__(self, other):
        import numpy as np
        if isinstance(other, spmatrix):
            if self.shape != other.shape:
                return True
            return csr_matrix(self._full != other._full)
        if np.isscalar(other):
            return csr_matrix(self._full != other)
        return NotImplemented

    def __abs__(self):
        return self._new(abs(self._full))

    def _indexed(self):
        if self.format in ('coo', 'bsr', 'dia'):
            raise TypeError(f"'{self.format}_matrix' object is not subscriptable")

    def __getitem__(self, key):
        import numpy as np
        self._indexed()
        if not isinstance(key, tuple):
            key = (key, slice(None))
        i, j = key
        got = self._full[i, j]
        if np.isscalar(got):
            return got
        # (a row or a column stays a matrix)
        rows = 1 if np.isscalar(i) else -1
        return self._new(got.reshape((rows, 1 if np.isscalar(j) else got.shape[-1])))

    def __setitem__(self, key, x):
        if self.format in ('coo', 'bsr', 'dia'):
            raise TypeError(f"'{self.format}_matrix' object does not support item assignment")
        if isinstance(x, spmatrix):
            x = x._full
        self._full[key] = x

    def __iter__(self):
        self._indexed()
        return iter([self[i] for i in range(self.shape[0])])

class csr_matrix(spmatrix):
    format = 'csr'
    _transposed = 'csc'

class csc_matrix(spmatrix):
    format = 'csc'
    _sum = 'csc'
    _transposed = 'csr'

class coo_matrix(spmatrix):
    format = 'coo'

class lil_matrix(spmatrix):
    format = 'lil'

class dia_matrix(spmatrix):
    format = 'dia'

class bsr_matrix(spmatrix):
    format = 'bsr'

_FORMATS = {'csr': csr_matrix, 'csc': csc_matrix, 'coo': coo_matrix, 'lil': lil_matrix,
            'dia': dia_matrix, 'bsr': bsr_matrix}
_NAMES = {'csr': 'Compressed Sparse Row', 'csc': 'Compressed Sparse Column', 'coo': 'COOrdinate',
          'lil': 'List of Lists', 'dia': 'DIAgonal', 'bsr': 'Block Sparse Row'}

def issparse(x):
    return isinstance(x, spmatrix)

def isspmatrix(x):
    return isinstance(x, spmatrix)

def eye(m, n=None, k=0, dtype=float, format=None):
    import numpy as np
    full = np.eye(m, m if n is None else n, k, dtype=dtype)
    return _FORMATS[format or 'dia'](full)

def identity(n, dtype='d', format=None):
    return eye(n, dtype=dtype, format=format)

def kron(A, B, format=None):
    import numpy as np
    A, B = coo_matrix(A), coo_matrix(B)
    dense = 2*B.count_nonzero() >= B.shape[0]*B.shape[1]
    if format is None:
        format = 'bsr' if dense else 'coo'
    full = np.kron(A._full, B._full)
    return bsr_matrix(full, blocksize=B.shape) if format == 'bsr' else _FORMATS[format](full)

def inv(A):
    import numpy as np
    from scipy.sparse.linalg import _not_ported
    if not isinstance(A, spmatrix):
        raise TypeError('Input must be a sparse matrix')
    if A.shape[0] != A.shape[1]:
        raise ValueError('matrix must be square')
    if A.format not in ('csc', 'csr'):
        _not_ported('the inverse of a matrix of this format')
    return A._new(np.linalg.inv(A._full), 'csc')
