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
from sympy.functions.elementary import exponential, hyperbolic, trigonometric
from sympy.functions.special import (bessel, error_functions, hyper,
                                     mathieu_functions, polynomials)
from sympy.logic import boolalg

CLASSES = [
    ("AtomicExpr", expr.AtomicExpr),
    ("Application", function.Application),
    ("DefinedFunction", function.DefinedFunction),
    ("NumberSymbol", numbers.NumberSymbol),
    ("MultiFactorial", factorials.MultiFactorial),
    ("Carmichael", combinatorial_numbers.carmichael),
    ("BooleanFunction", boolalg.BooleanFunction),
    # (base classes, which can be called all the same)
    ("BooleanAtom", boolalg.BooleanAtom),
    ("CombinatorialFunction", factorials.CombinatorialFunction),
    ("ExpBase", exponential.ExpBase),
    ("HyperbolicFunction", hyperbolic.HyperbolicFunction),
    ("InverseHyperbolicFunction", hyperbolic.InverseHyperbolicFunction),
    ("TrigonometricFunction", trigonometric.TrigonometricFunction),
    ("InverseTrigonometricFunction", trigonometric.InverseTrigonometricFunction),
    ("AiryBase", bessel.AiryBase),
    ("BesselBase", bessel.BesselBase),
    ("SphericalBesselBase", bessel.SphericalBesselBase),
    ("SphericalHankelBase", bessel.SphericalHankelBase),
    ("FresnelIntegral", error_functions.FresnelIntegral),
    ("HyperRep", hyper.HyperRep),
    ("TupleParametersBase", hyper.TupleParametersBase),
    ("MathieuBase", mathieu_functions.MathieuBase),
    ("OrthogonalPolynomial", polynomials.OrthogonalPolynomial),
]

TAGS = []
