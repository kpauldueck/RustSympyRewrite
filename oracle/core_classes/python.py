"""The class of functions without objects of its own that Python code derives
its classes from; DefinedFunction is in core.py (see oracle/gen_core_tables.py)."""

import sympy as sp

CLASSES = [
    ("FunctionBase", sp.Function),
]

TAGS = []
