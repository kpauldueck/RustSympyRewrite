"""The classes of functions without objects of their own that Python code
derives its classes from (see oracle/gen_core_tables.py)."""

import sympy as sp
from sympy.core.function import DefinedFunction

CLASSES = [
    ("FunctionBase", sp.Function),
    ("DefinedFunctionBase", DefinedFunction),
]

TAGS = []
