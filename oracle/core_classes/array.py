"""The classes of sympy.tensor.array and sympy.tensor.functions that rsympy
models (see oracle/gen_core_tables.py)."""

from sympy.tensor import functions
from sympy.tensor.array import array_comprehension
from sympy.tensor.array import array_derivatives
from sympy.tensor.array import dense_ndim_array
from sympy.tensor.array import ndim_array
from sympy.tensor.array import sparse_ndim_array
from sympy.tensor.array.expressions import array_expressions

CLASSES = [
    ("ImmutableDenseNDimArray", dense_ndim_array.ImmutableDenseNDimArray),
    ("ImmutableSparseNDimArray", sparse_ndim_array.ImmutableSparseNDimArray),
    ("ArrayComprehension", array_comprehension.ArrayComprehension),
    ("ArrayComprehensionMap", array_comprehension.ArrayComprehensionMap),
    ("ArrayDerivative", array_derivatives.ArrayDerivative),
    ("TensorProduct", functions.TensorProduct),
] + [
    (name, getattr(array_expressions, name))
    for name in [
        "ArraySymbol", "ArrayElement", "ZeroArray", "OneArray",
        "ArrayTensorProduct", "ArrayAdd", "PermuteDims", "ArrayDiagonal",
        "ArrayContraction", "ArrayElementwiseApplyFunc", "Reshape",
    ]
]

TAGS = [
    ("NDimArray", ndim_array.NDimArray),
]
