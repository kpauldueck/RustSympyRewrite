"""Classes of sympy.core, functions and logic that have few methods of their
own here (see oracle/gen_core_tables.py): what they override and rsympy has
not ported says so. The other classes of these packages are in
gen_core_tables.py itself.
"""

from sympy.core import expr
from sympy.core import function
from sympy.core import numbers
from sympy.functions.combinatorial import factorials
from sympy.functions.combinatorial import numbers as combinatorial_numbers
from sympy.logic import boolalg

CLASSES = [
    ("AtomicExpr", expr.AtomicExpr),
    ("Application", function.Application),
    ("DefinedFunction", function.DefinedFunction),
    ("NumberSymbol", numbers.NumberSymbol),
    ("MultiFactorial", factorials.MultiFactorial),
    ("Carmichael", combinatorial_numbers.carmichael),
    ("BooleanFunction", boolalg.BooleanFunction),
]

TAGS = []
