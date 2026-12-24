"""The classes of sympy.tensor.array.expressions that rsympy models (see oracle/gen_core_tables.py)."""

from sympy.tensor.array import array_derivatives
from sympy.tensor.array.expressions import array_expressions

CLASSES = [
    ("ArraySymbol", array_expressions.ArraySymbol),
    ("ArrayElement", array_expressions.ArrayElement),
    ("ZeroArray", array_expressions.ZeroArray),
    ("OneArray", array_expressions.OneArray),
    ("ArrayTensorProduct", array_expressions.ArrayTensorProduct),
    ("ArrayAdd", array_expressions.ArrayAdd),
    ("PermuteDims", array_expressions.PermuteDims),
    ("ArrayDiagonal", array_expressions.ArrayDiagonal),
    ("ArrayElementwiseApplyFunc", array_expressions.ArrayElementwiseApplyFunc),
    ("ArrayContraction", array_expressions.ArrayContraction),
    ("Reshape", array_expressions.Reshape),
    ("ArrayDerivative", array_derivatives.ArrayDerivative),
]

TAGS = []
