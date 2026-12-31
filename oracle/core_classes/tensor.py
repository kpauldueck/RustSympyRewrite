"""The classes of sympy.tensor.tensor and sympy.tensor.toperators that rsympy
models (see oracle/gen_core_tables.py)."""

from sympy.tensor import tensor
from sympy.tensor import toperators

CLASSES = [
    ("TensorIndexType", tensor.TensorIndexType),
    ("TensorIndex", tensor.TensorIndex),
    ("WildTensorIndex", tensor.WildTensorIndex),
    ("TensorSymmetry", tensor.TensorSymmetry),
    ("TensorType", tensor.TensorType),
    ("TensorHead", tensor.TensorHead),
    ("WildTensorHead", tensor.WildTensorHead),
    ("Tensor", tensor.Tensor),
    ("WildTensor", tensor.WildTensor),
    ("TensMul", tensor.TensMul),
    ("TensAdd", tensor.TensAdd),
    ("TensorElement", tensor.TensorElement),
    ("WildTensExpr", tensor._WildTensExpr),
    ("PartialDerivative", toperators.PartialDerivative),
]

TAGS = [
    ("TensExpr", tensor.TensExpr),
]
