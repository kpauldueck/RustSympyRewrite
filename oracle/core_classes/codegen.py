"""The classes of `sympy.codegen` that rsympy-core models: (Rust ClassId
variant, SymPy class), read by oracle/gen_core_tables.py."""

from sympy.codegen import cfunctions, numpy_nodes, scipy_nodes

CLASSES = [
    ("Expm1", cfunctions.expm1),
    ("Log1p", cfunctions.log1p),
    ("Exp2", cfunctions.exp2),
    ("Log2", cfunctions.log2),
    ("Fma", cfunctions.fma),
    ("Log10", cfunctions.log10),
    ("SqrtFunction", cfunctions.Sqrt),
    ("CbrtFunction", cfunctions.Cbrt),
    ("Hypot", cfunctions.hypot),
    ("IsNan", cfunctions.isnan),
    ("IsInf", cfunctions.isinf),
    ("Logaddexp", numpy_nodes.logaddexp),
    ("Logaddexp2", numpy_nodes.logaddexp2),
    ("Maximum", numpy_nodes.maximum),
    ("Minimum", numpy_nodes.minimum),
    ("Cosm1", scipy_nodes.cosm1),
    ("Powm1", scipy_nodes.powm1),
]
