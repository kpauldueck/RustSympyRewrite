# numpy.ma for arrays in which nothing is masked
import numpy as np

class MaskedArray:
    def __init__(self, data):
        self.data = np.array(data)

    mask = False

    @property
    def T(self):
        return MaskedArray(self.data.T)

    @property
    def shape(self):
        return self.data.shape

    @property
    def ndim(self):
        return self.data.ndim

    @property
    def size(self):
        return self.data.size

    @property
    def dtype(self):
        return self.data.dtype

    def __len__(self):
        return len(self.data)

    def __getitem__(self, i):
        item = self.data[i]
        return MaskedArray(item) if isinstance(item, np.ndarray) else item

    def reshape(self, *shape):
        return MaskedArray(self.data.reshape(*shape))

    def filled(self, fill_value=None):
        return self.data

    def tolist(self):
        return self.data.tolist()

def array(data):
    return MaskedArray(data.data if isinstance(data, MaskedArray) else data)

def concatenate(arrays, axis=0):
    return MaskedArray(np.concatenate([array(a).data for a in arrays], axis=axis))
